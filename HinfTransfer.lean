import HinfInteger
import HinfQuantitative

/-! ## Transfer -/
section


open Polynomial
open scoped ComplexConjugate
namespace Hinf
open IntExpansion

/-- A dense integer input. The last pair is at power N. -/
abbrev Dense (N : ℕ) := Fin (N+1) → ℤ × ℤ

def realTable (N : ℕ) (xs : List Entry) : Dense N :=
  fun i => ((read xs i.val).1.1, (read xs i.val).2.1)

/-- Executable function on integer data. The imaginary coordinates are dropped
only after forming the polynomial sums with both reflected terms. -/
def emit {m : ℕ} (a : Fin m → ℕ) : Dense (16*m+24) :=
  realTable (16*m+24) (assemble a).1

/-- The boundary function of a dense integer polynomial pair. -/
noncomputable def interpret {N : ℕ} (v : Dense N) (z : ℂ) : ℂ :=
  (polyOf (fun j => ((v j).1:ℂ))).eval z / (polyOf (fun j => ((v j).2:ℂ))).eval z

private theorem integer_coordinate {D : ℕ} {z : ℂ} {x : Reg}
    (hr : conj z = z) (h : value x = (D:ℂ)*z) :
    (x.1:ℂ) = (D:ℂ)*z := by
  have hc : conj (value x) = value x := by rw [h,map_mul,map_natCast,hr]
  have hi := Complex.conj_eq_iff_im.mp hc
  have hz : (x.2 : ℝ) = 0 := by simpa [value] using hi
  have h0 : x.2 = 0 := by exact_mod_cast hz
  simpa [value,h0] using h

private theorem interpret_table {N W : ℕ} {P Q : ℂ[X]} {xs : List Entry}
    (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N)
    (hr : ∀ k, conj (P.coeff k) = P.coeff k) (ht : ∀ k, conj (Q.coeff k) = Q.coeff k)
    (hW : 0 < W) (he : decode xs = clearedTable (W:ℂ) P Q) :
    interpret (realTable N xs) = (fun z => P.eval z / Q.eval z) := by
  have h₁ : polyOf (fun j => ((realTable N xs j).1:ℂ)) = C (W:ℂ) * P := by
    refine Eq.trans ?_ (polyOf_reconstruct ((natDegree_C_mul_le _ _).trans hp))
    apply congrArg polyOf
    funext j
    rw [coeff_C_mul]
    exact integer_coordinate (D := W) (x := (read xs j.val).1) (hr j.val) (congrArg Prod.fst (congrFun he j.val))
  have h₂ : polyOf (fun j => ((realTable N xs j).2:ℂ)) = C (W:ℂ) * Q := by
    refine Eq.trans ?_ (polyOf_reconstruct ((natDegree_C_mul_le _ _).trans hq))
    apply congrArg polyOf
    funext j
    rw [coeff_C_mul]
    exact integer_coordinate (D := W) (x := (read xs j.val).2) (ht j.val) (congrArg Prod.snd (congrFun he j.val))
  funext z
  unfold interpret
  rw [h₁,h₂,eval_mul,eval_mul,eval_C,mul_div_mul_left _ _ (by exact_mod_cast hW.ne' : (W:ℂ) ≠ 0)]

/-- The emitted integer coefficients represent exactly the same rational
function as the analytically defined instance. -/
theorem emit_correct {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    interpret (emit a) = instanceFunction a := by
  obtain ⟨W,hW,_,he⟩ := assemble_correct hm a ha
  obtain ⟨hp,hq,_⟩ := encoded_polynomials hm a ha
  obtain ⟨hr,ht⟩ := mirror_poly (centers (sampleSites m) (dyadic (precision a)))
    (roundedWeights (fun i => (a i:ℝ)) (precision a)) (dyadic (precision a))
  exact interpret_table hp hq.le hr ht hW he

def valueBits {m : ℕ} (a : Fin m → ℕ) := 3*precision a+3

theorem valueBits_le {m : ℕ} (a : Fin m → ℕ) :
    valueBits a ≤ 3600*(inputLength a)^4+3 := by
  unfold valueBits
  have := precision_le a
  omega

/-- A solver returning a rational number to the specified absolute precision
decides Product Partition by a single comparison of rationals. -/
theorem value_transfer {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (e : Bool) (v : ℚ)
    (hv : |(v:ℝ) - optimum m e (interpret (emit a))| ≤ (dyadic (valueBits a) : ℝ)) :
    ProductPartition a ↔ v < 1 - (dyadic (precision a))^3/4 := by
  have he : dyadic (valueBits a) = (dyadic (precision a))^3/8 := by
    unfold dyadic valueBits
    rw [pow_add, mul_comm 3 (precision a), pow_mul]
    norm_num
    ring
  rw [emit_correct hm a ha,he] at hv
  push_cast at hv
  exact_mod_cast read_approximate_value hm a ha e v hv

/-- Transfer any Boolean threshold decider defined on stable, reduced targets
of degree 16m+24. The input to the decider is the executable integer array. -/
theorem decision_transfer {m : ℕ} (hm : 1 ≤ m)
    (decider : Dense (16*m+24) → Bool)
    (correct : ∀ v, Target (16*m+24) (interpret v) →
      (decider v = true ↔ Fits m (interpret v)))
    (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    decider (emit a) = true ↔ ProductPartition a := by
  obtain ⟨_,_,_,_,_,_,_,ht,hf,_⟩ := full_reduction hm a ha
  have h := correct (emit a)
  rw [emit_correct hm a ha] at h
  exact (h ht).trans hf.symm

end Hinf

namespace Hinf
open IntExpansion
open scoped ComplexConjugate

private theorem emitted_bound {b W : ℕ} {z : ℂ} {r : Reg} (hw : W ≤ 2^b)
    (he : value r = (W:ℂ)*z) (hb : ∃ c : ℤ, |(c:ℝ)| ≤ 2^b ∧
      ∃ D : ℕ, 0 < D ∧ z = (c:ℂ)/(D:ℂ)) :
    r.1.natAbs.size ≤ 2*b + 1 := by
  obtain ⟨c,hc,D,hD,hz⟩ := hb
  have hw' : (W:ℝ) ≤ 2^b := by exact_mod_cast hw
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D from hD)
  have h₁ : |(r.1:ℝ)| ≤ (2:ℝ)^(2*b) := by
    have h := Complex.abs_re_le_norm (value r)
    rw [show (value r).re = (r.1:ℝ) by simp [value],he,hz,norm_mul,
      Complex.norm_natCast,norm_div,Complex.norm_natCast,Complex.norm_intCast] at h
    rw [two_mul,pow_add]
    exact h.trans (mul_le_mul hw' ((div_le_self (abs_nonneg _) hd').trans hc)
      (by positivity) (by positivity))
  have h₂ := h₁.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
    (Nat.lt_succ_self (2*b)))
  rw [← Int.cast_abs, ← Int.cast_natAbs] at h₂
  apply Nat.size_le.mpr
  exact_mod_cast h₂

private theorem table_bound {b N W : ℕ} {P Q : ℂ[X]} {xs : List Entry}
    (hb : CoeffEncoding b P Q) (hw : W ≤ 2^b)
    (hs : decode xs = clearedTable (W:ℂ) P Q) (i : Fin (N+1)) :
    (realTable N xs i).1.natAbs.size ≤ 2*b+1 ∧
    (realTable N xs i).2.natAbs.size ≤ 2*b+1 := by
  obtain ⟨D,hD,_,hc⟩ := hb
  obtain ⟨x,hx,hx'⟩ := hc (P) (Or.inl rfl) i.val
  obtain ⟨y,hy,hy'⟩ := hc (Q) (Or.inr rfl) i.val
  have h := congrFun hs i.val
  change pair (read xs i.val) =
    ((W:ℂ)*(P).coeff i.val,(W:ℂ)*(Q).coeff i.val) at h
  exact ⟨emitted_bound (r := (read xs i.val).1) (z := P.coeff i.val) hw (congrArg Prod.fst h)
    ⟨x,hx,D,hD,hx'⟩,
    emitted_bound (r := (read xs i.val).2) (z := Q.coeff i.val) hw (congrArg Prod.snd h)
    ⟨y,hy,D,hD,hy'⟩⟩

/-- Bit widths of the actual integer array produced by the algorithm.
One additional bit per signed integer suffices for the sign. -/
theorem emit_size {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (i : Fin (16*m+24+1)) :
    (emit a i).1.natAbs.size ≤ 2*(2000000*(inputLength a)^5)+1 ∧
    (emit a i).2.natAbs.size ≤ 2*(2000000*(inputLength a)^5)+1 := by
  obtain ⟨W,_,hw,hs⟩ := assemble_correct hm a ha
  exact table_bound (output_bits hm a ha) hw hs i

end Hinf

namespace Hinf

/-- The main theorem on the output of the integer program. The two counters
measure the indicated loops, with one pass per unreflected sample and one
expansion over all terms. They do not measure Turing machine steps. -/
theorem verified_reduction {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    let L := inputLength a
    let ε := (dyadic (precision a) : ℝ)
    let G := interpret (emit a)
    precision a ≤ 1200*L^4 ∧ valueBits a ≤ 3600*L^4+3 ∧ 0 < ε ∧
    (∀ i, (emit a i).1.natAbs.size ≤ 2*(2000000*L^5)+1 ∧
      (emit a i).2.natAbs.size ≤ 2*(2000000*L^5)+1) ∧
    (∑ ij : SiteIndex m × Fin 4,
      ((preparedSample a ij.1).ops + 2*(3*roundingBits a+1))) ≤ 500000*L^5 ∧
    (assemble a).2 = 18*(16*m+24)*((16*m+24)+3) ∧
    Target (16*m+24) G ∧
    (ProductPartition a ↔ Fits m G) ∧
    (ProductPartition a ↔ StrictFit m ε G) ∧
    ∀ e : Bool,
      (ProductPartition a → optimum m e G ≤ 1 - ε^3/2) ∧
      (¬ProductPartition a → 1 ≤ optimum m e G) ∧
      (ProductPartition a ↔ optimum m e G < 1) := by
  dsimp only
  rw [emit_correct hm a ha]
  obtain ⟨hp,he,_,_,_,_,_,ht,hf,hs,hg⟩ := full_reduction hm a ha
  exact ⟨hp,valueBits_le a,he,emit_size hm a ha,sample_and_bisection_count a,
    (assemble_cost a).2,ht,hf,hs,hg⟩

end Hinf

end
