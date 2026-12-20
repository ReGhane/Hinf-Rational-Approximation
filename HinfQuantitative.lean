import HinfEquivalence
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Design -/
section


open Polynomial
open scoped ComplexConjugate

namespace Hinf

/-- All non-real Cayley sites used by the phase map. -/
noncomputable def phaseSites (m : ℕ) : Finset ℂ :=
  positiveSites m ∪ (positiveSites m).image (starRingEnd ℂ)

theorem phaseSites_card (m : ℕ) : 4*m < (phaseSites m).card :=
  (positiveSites_spec m).2.2.2.2

theorem phaseSites_unit {m : ℕ} (p : ℂ) (hp : p ∈ phaseSites m) : ‖p‖ = 1 := by
  have h := (positiveSites_spec m).2.1
  rcases Finset.mem_union.mp hp with hl | hr
  · exact h p hl
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    rw [Complex.norm_conj, h q hq]

theorem phaseSites_sub (m : ℕ) : phaseSites m ⊆ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ) := by
  have hsub : positiveSites m ⊆ sampleSites m :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  intro p hp
  rcases Finset.mem_union.mp hp with hl | hr
  · exact Finset.mem_union_left _ (hsub hl)
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsub hq))

theorem phaseSites_nonreal {m : ℕ} (p : ℂ) (hp : p ∈ phaseSites m) : p ≠ 1 ∧ p ≠ -1 := by
  have h := (positiveSites_spec m).2.2.2.1
  rcases Finset.mem_union.mp hp with hl | hr
  · exact h p hl
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h1,h2⟩ := h q hq
    constructor
    · intro he
      apply h1
      simpa using congrArg (starRingEnd ℂ) he
    · intro he
      apply h2
      simpa using congrArg (starRingEnd ℂ) he

/-- The monic polynomial whose roots encode the list and the extra zeros. -/
noncomputable def designPoly {m : ℕ} (a : Fin m → ℕ) : ℂ[X] :=
  X^m * ∏ i, (X - C (shift (a i : ℝ) : ℂ))

theorem design_degree {m : ℕ} (a : Fin m → ℕ) : (designPoly a).natDegree = 2*m := by
  have hnz : (∏ i, (X - C (shift (a i : ℝ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  rw [designPoly, natDegree_mul (pow_ne_zero _ X_ne_zero) hnz,
    natDegree_X_pow, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  simp [two_mul]

theorem design_monic {m : ℕ} (a : Fin m → ℕ) : (designPoly a).Monic :=
  (monic_X_pow m).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

theorem design_eval {m : ℕ} (a : Fin m → ℕ) (x : ℂ) :
    (designPoly a).eval x = x^m * ∏ i, (x - (shift (a i : ℝ) : ℂ)) := by
  simp only [designPoly, eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C]

theorem design_roots {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    (x : ℂ) (hx : (designPoly a).eval x = 0) : ‖x‖ < 1 := by
  rw [design_eval] at hx
  rcases mul_eq_zero.mp hx with h | h
  · have hx0 : x = 0 := by_contra fun hne => pow_ne_zero m hne h
    simp [hx0]
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    have ha' : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
    rw [sub_eq_zero.mp hi, Complex.norm_of_nonneg (shift_range ha').1]
    exact (shift_range ha').2

end Hinf

end

/-! ## Height -/
section

open Polynomial
open scoped ComplexConjugate

namespace Hinf

/-- Gaussian integer coordinates. -/
def GaussianInt (z : ℂ) : Prop := ∃ x y : ℤ, z = (x:ℂ) + (y:ℂ)*Complex.I

namespace GaussianInt

variable {z w : ℂ}

theorem ofNat (a : ℕ) : GaussianInt (a:ℂ) := ⟨a,0,by simp⟩
theorem one : GaussianInt 1 := ⟨1,0,by simp⟩
theorem I : GaussianInt Complex.I := ⟨0,1,by simp⟩

theorem add (hz : GaussianInt z) (hw : GaussianInt w) : GaussianInt (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a+c, b+d, by push_cast; ring⟩

theorem sub (hz : GaussianInt z) (hw : GaussianInt w) : GaussianInt (z - w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a-c, b-d, by push_cast; ring⟩

theorem mul (hz : GaussianInt z) (hw : GaussianInt w) : GaussianInt (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a*c - b*d, a*d + b*c, ?_⟩
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem «conj» (hz : GaussianInt z) : GaussianInt (conj z) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨a, -b, by simp⟩

theorem pow (hz : GaussianInt z) (n : ℕ) : GaussianInt (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, GaussianInt (f i)) :
    GaussianInt (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f GaussianInt (fun _ _ => mul) one h

end GaussianInt

/-- The encoded input length dominates twice its order for positive lists. -/
theorem length_lower {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i) :
    2*m+2 ≤ inputLength a := by
  have h : ∑ _ : Fin m, (1:ℕ) ≤ ∑ i, (a i).size :=
    Finset.sum_le_sum fun i _ => Nat.size_pos.mpr (ha i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  unfold inputLength
  omega

theorem weight_upper {m : ℕ} (a : Fin m → ℕ) :
    weight (fun i => (a i : ℝ)) ≤ (2:ℝ)^(inputLength a) := by
  have hbit (i : Fin m) : (a i:ℝ) + 1 ≤ 2 ^ (a i).size := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_size_self (a i))
  calc
    _ ≤ ∏ i, (2:ℝ) ^ (a i).size :=
      Finset.prod_le_prod (fun i _ => add_nonneg (Nat.cast_nonneg (a i)) zero_le_one)
        (fun i _ => hbit i)
    _ = (2:ℝ)^(∑ i, (a i).size) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold inputLength; omega)

theorem clear_cayley (j : ℕ) :
    GaussianInt (((1+(j:ℝ)^2 : ℝ):ℂ) * cayley (j:ℝ)) := by
  have he : (((1+(j:ℝ)^2 : ℝ):ℂ) * cayley (j:ℝ)) = (1+(j:ℂ)*Complex.I)^2 := by
    rw [cayley, ← mul_div_assoc, div_eq_iff (cayley_den _)]
    push_cast
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  rw [he]
  exact (GaussianInt.one.add ((GaussianInt.ofNat j).mul GaussianInt.I)).pow 2

theorem phaseSites_clear {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    (p : ℂ) (hp : p ∈ phaseSites m) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ (2:ℝ)^(2*inputLength a) ∧
      GaussianInt (d:ℂ) ∧ GaussianInt ((d:ℂ)*p) := by
  have pos (q : ℂ) (hq : q ∈ positiveSites m) :
      ∃ d : ℝ, 1 ≤ d ∧ d ≤ (2:ℝ)^(2*inputLength a) ∧
        GaussianInt (d:ℂ) ∧ GaussianInt ((d:ℂ)*q) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hj : (i:ℝ) + 2 ≤ (2:ℝ)^(inputLength a) := by
      have hi' := Finset.mem_range.mp hi
      have hl := length_lower ha
      have htw := Nat.lt_two_pow_self (n := inputLength a)
      exact_mod_cast (show i+2 ≤ 2^inputLength a by omega)
    refine ⟨1+((i+1:ℕ):ℝ)^2, le_add_of_nonneg_right (sq_nonneg _), ?_, ?_, ?_⟩
    · rw [mul_comm 2 (inputLength a), pow_mul]
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hj 2)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact GaussianInt.one.add ((GaussianInt.ofNat _).pow _)
    · simpa using clear_cayley (i+1)
  rcases Finset.mem_union.mp hp with hl|hr
  · exact pos p hl
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨d,hd,hd',hdg,hp'⟩ := pos q hq
    exact ⟨d,hd,hd',hdg,by simpa only [map_mul, Complex.conj_ofReal] using hp'.conj⟩

private theorem clear_shift (a : ℕ) :
    GaussianInt ((((a:ℝ)+1 : ℝ):ℂ) * (shift (a:ℝ):ℂ)) := by
  have h : ((a:ℝ)+1) * shift (a:ℝ) = (a:ℝ)-1 :=
    mul_div_cancel₀ _ (by positivity)
  rw [← Complex.ofReal_mul, h, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
  exact (GaussianInt.ofNat a).sub GaussianInt.one


private theorem clear_design {m : ℕ} (a : Fin m → ℕ) {p : ℂ} {d : ℝ}
    (hd : GaussianInt (d:ℂ)) (hp : GaussianInt ((d:ℂ)*p)) :
    GaussianInt (((weight (fun i => (a i : ℝ)) * d^(2*m) : ℝ) : ℂ) *
      (designPoly a).eval p) := by
  have hi (i : Fin m) :
      GaussianInt ((((a i:ℝ)+1 : ℝ):ℂ) * (d:ℂ) * (p - (shift (a i:ℝ):ℂ))) := by
    have hn : GaussianInt (((a i:ℝ)+1 : ℝ):ℂ) := by
      push_cast
      exact (GaussianInt.ofNat _).add GaussianInt.one
    rw [mul_sub, mul_assoc, mul_right_comm _ (d:ℂ) _]
    exact (hn.mul hp).sub ((clear_shift _).mul hd)
  have hprod := GaussianInt.prod Finset.univ (fun i _ => hi i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hprod
  have hpow := hp.pow m
  rw [mul_pow] at hpow
  rw [design_eval, weight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod, two_mul,
    pow_add]
  convert hpow.mul hprod using 1
  ring

private theorem clear_site_power {p : ℂ} {d : ℝ} (hd : GaussianInt (d:ℂ))
    (hp : GaussianInt ((d:ℂ)*p)) {k n : ℕ} (hk : k ≤ n) :
    GaussianInt (((d^n : ℝ):ℂ) * p^k) := by
  have h := (hd.pow (n-k)).mul (hp.pow k)
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk] at h
  rwa [Complex.ofReal_pow]

private theorem clear_design_bounds {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ (2:ℝ)^(2*inputLength a)) :
    1 ≤ weight (fun i => (a i:ℝ)) * d^(4*m) ∧
    weight (fun i => (a i:ℝ)) * d^(4*m) ≤ (2:ℝ)^(4*(inputLength a)^2) := by
  have hA : 1 ≤ weight (fun i => (a i:ℝ)) := by
    unfold weight
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ))
      (g := fun i => (a i:ℝ) + 1) (fun _ _ => zero_le_one)
      (fun i _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
    simpa using h
  refine ⟨one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hd),?_⟩
  have hex : inputLength a + 2*inputLength a*(4*m) ≤ 4*(inputLength a)^2 := by
    nlinarith only [Nat.mul_le_mul_left (inputLength a) (length_lower ha),
      Nat.zero_le (inputLength a)]
  calc
    _ ≤ (2:ℝ)^(inputLength a) * ((2:ℝ)^(2*inputLength a))^(4*m) :=
      mul_le_mul (weight_upper a) (pow_le_pow_left₀ (zero_le_one.trans hd) hd' _)
        (pow_nonneg (zero_le_one.trans hd) _) (by positivity)
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hex

/-- The same real multiplier clears all entries of a phase row and of its
Vandermonde row. It is controlled by a quadratic number of bits. -/
theorem site_clear {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) (p : ℂ) (hp : p ∈ phaseSites m) :
    ∃ D : ℝ, 1 ≤ D ∧ D ≤ (2:ℝ)^(4*(inputLength a)^2) ∧
      ∀ k : ℕ, k ≤ 2*m → (∃ x y : ℤ, (D:ℂ)*p^k = (x:ℂ)+(y:ℂ)*Complex.I) ∧
        (∃ x y : ℤ, (D:ℂ)*(p^k*conj ((designPoly a).eval p)) = (x:ℂ)+(y:ℂ)*Complex.I) := by
  obtain ⟨d,hd,hd',hdg,hpg⟩ := phaseSites_clear ha p hp
  obtain ⟨h₁,h₂⟩ := clear_design_bounds ha hd hd'
  refine ⟨_,h₁,h₂,?_⟩
  have hA : GaussianInt ((weight (fun i => (a i:ℝ))):ℂ) := by
    unfold weight
    rw [Complex.ofReal_prod]
    apply GaussianInt.prod
    intro i _
    push_cast
    exact (GaussianInt.ofNat _).add GaussianInt.one
  intro k hk
  constructor
  · have h := hA.mul (clear_site_power hdg hpg (hk.trans (by omega : 2*m ≤ 4*m)))
    rw [Complex.ofReal_mul, mul_assoc]
    exact h
  · have ht := (clear_design a hdg hpg).conj
    rw [map_mul, Complex.conj_ofReal] at ht
    have h := (clear_site_power hdg hpg hk).mul ht
    change GaussianInt _
    rw [show 4*m = 2*m + 2*m by omega, pow_add, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [Complex.ofReal_mul] at h
    convert h using 1
    ring

end Hinf

end

/-! ## Matrix -/
section





open Matrix
namespace Hinf

/-- A full-column-rank matrix has a nonsingular square row selection.
Expand the determinant of the product of a left inverse with the matrix
by multilinearity in the rows. -/
private theorem pick_minor {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ)
    (hker : ∀ v : β → ℝ, (∀ i, ∑ j, A i j * v j = 0) → ∀ j, v j = 0) :
    ∃ e : β → α, (A.submatrix e id).det ≠ 0 := by
  classical
  have hzero : LinearMap.ker A.mulVecLin = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.mpr fun v hv => funext (hker v (congrFun hv))
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective hzero
  let D := LinearMap.toMatrix' g
  have hDA : D * A = 1 := by
    change g.comp A.toLin' = LinearMap.id at hg
    rw [← LinearMap.toMatrix'_toLin' A, show D = LinearMap.toMatrix' g from rfl,
      ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  let f := (Matrix.detRowAlternating (R := ℝ) (n := β)).toMultilinearMap
  have hid : (fun i => ∑ k : α, D i k • A k) = (1 : Matrix β β ℝ) := by
    rw [← hDA]
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
  by_contra! h
  have hbad : (1 : ℝ) = 0 := by
    calc
      1 = (1 : Matrix β β ℝ).det := Matrix.det_one.symm
      _ = f (fun i => ∑ k : α, D i k • A k) := by rw [hid]; rfl
      _ = ∑ e : β → α, f (fun i => D i (e i) • A (e i)) :=
        f.map_sum (α := fun _ => α) (fun i k => D i k • A k)
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        rw [f.map_smul_univ (fun i => D i (e i)) (fun i => A (e i))]
        change _ • (A.submatrix e id).det = 0
        rw [h e, smul_zero]
  exact one_ne_zero hbad

/-- A nonzero determinant of an integer matrix has absolute value at least one. -/
private theorem integer_det_min {β : Type} [Fintype β] [DecidableEq β] (A : Matrix β β ℝ)
    (hi : ∀ i j, ∃ z : ℤ, A i j = z) (hd : A.det ≠ 0) : 1 ≤ |A.det| := by
  choose z hz using hi
  let Z : Matrix β β ℤ := Matrix.of z
  have he : A = Z.map (fun x => (x:ℝ)) := Matrix.ext fun i j => hz i j
  rw [he, ← Int.cast_det] at hd ⊢
  have hne : Z.det ≠ 0 := fun h => hd (by rw [h, Int.cast_zero])
  exact_mod_cast Int.one_le_abs hne

/-- Determinant estimate with one column controlled by the residual. -/
private theorem residual_det {β : Type} [Fintype β] [DecidableEq β] (A : Matrix β β ℝ)
    {B δ : ℝ} (hB : 1 ≤ B)
    (hb : ∀ i j, |A i j| ≤ B) (y : β → ℝ) (hy : ∀ i, |y i| ≤ δ) (j : β) :
    |(A.updateCol j y).det| ≤ (Nat.factorial (Fintype.card β) : ℝ) * B^(Fintype.card β) * δ := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm β, B^(Fintype.card β) * δ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
      refine mul_le_mul ?_ (hy _) (abs_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
      calc
        _ ≤ ∏ _ ∈ (Finset.univ : Finset β).erase j, B := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro i hi
          rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]
          exact hb _ _
        _ ≤ B^(Fintype.card β) := by
          rw [Finset.prod_const]
          exact pow_le_pow_right₀ hB (Finset.card_le_univ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

/-- Explicit quantitative injectivity over real vectors for a rectangular
integer matrix with trivial kernel. -/
theorem int_matrix_bound {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (hi : ∀ i j, ∃ z : ℤ, A i j = z)
    (hker : ∀ v : β → ℝ, (∀ i, ∑ j, A i j * v j = 0) → ∀ j, v j = 0)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hb : ∀ i j, |A i j| ≤ B)
    (v : β → ℝ) (hv : ∀ i, |∑ j, A i j * v j| ≤ δ) :
    ∀ j, |v j| ≤ (Fintype.card β : ℝ) * (Nat.factorial (Fintype.card β) : ℝ) *
      B^(Fintype.card β) * δ := by
  classical
  intro j
  obtain ⟨e, he⟩ := pick_minor A hker
  let C := A.submatrix e id
  have hdet : 1 ≤ |C.det| := integer_det_min C (fun i l => hi (e i) l) he
  have heq : C.cramer (C *ᵥ v) = C.det • v := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hres := residual_det C hB (fun i l => hb (e i) l) (C *ᵥ v) (fun i => hv (e i)) j
  rw [← Matrix.cramer_apply, heq, Pi.smul_apply, smul_eq_mul, abs_mul] at hres
  apply ((le_mul_of_one_le_left (abs_nonneg _) hdet).trans hres).trans
  have hc : (1:ℝ) ≤ Fintype.card β := by
    exact_mod_cast (show 1 ≤ Fintype.card β from Fintype.card_pos_iff.mpr ⟨j⟩)
  have hp : 0 ≤ B := zero_le_one.trans hB
  rw [mul_assoc (Fintype.card β : ℝ), mul_assoc (Fintype.card β : ℝ)]
  exact le_mul_of_one_le_left
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) hδ) hc

end Hinf

end

/-! ## Numeric -/
section


namespace Hinf

/-- One row of the phase or evaluation matrix can be cleared at this scale. -/
noncomputable def rowSize {m : ℕ} (a : Fin m → ℕ) : ℝ := (2:ℝ)^(4*(inputLength a)^2)

theorem rowSize_one_le {m : ℕ} (a : Fin m → ℕ) : 1 ≤ rowSize a :=
  one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))

/-- Each positive input contributes at least one binary digit and a separator. -/
theorem inputLength_lower {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    2*m+2 ≤ inputLength a := by
  have h : m ≤ ∑ i, (a i).size := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin m => 1) (g := fun i => (a i).size)
      (fun i _ => Nat.size_pos.mpr (ha i))
  unfold inputLength
  omega

theorem weight_row {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    weight (fun i => (a i : ℝ)) ≤ rowSize a := by
  have hbit (i : Fin m) : (a i : ℝ) + 1 ≤ 2 ^ (a i).size := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_size_self (a i))
  have hlen := inputLength_lower a ha
  have hsq : inputLength a ≤ (inputLength a)^2 :=
    Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) _
  have hsum : (∑ i, (a i).size) ≤ inputLength a := by unfold inputLength; omega
  unfold weight rowSize
  calc
    _ ≤ ∏ i, (2:ℝ) ^ (a i).size :=
      Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hbit i)
    _ = (2:ℝ)^(∑ i, (a i).size) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega)

private theorem row_factor_bound {r L : ℕ} (hL : 2 ≤ L) (hr : r ≤ 2*L) :
    2 * (r:ℝ) * (Nat.factorial r : ℝ) * (((2:ℝ)^(4*L^2))^2)^r *
      ((2:ℝ)^(4*L^2)) ≤ ((2:ℝ)^(12*L^3))^3 := by
  have h₂ : 1 ≤ (2:ℝ) := by norm_num
  have hsize : (r:ℝ) ≤ (2:ℝ)^(2*L) := by
    exact_mod_cast hr.trans (Nat.lt_two_pow_self (n := 2*L)).le
  have hfac : (Nat.factorial r : ℝ) ≤ ((2:ℝ)^(2*L))^(2*L) := by
    calc
      _ ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
      _ ≤ ((2:ℝ)^(2*L))^r := pow_le_pow_left₀ (Nat.cast_nonneg _) hsize _
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ h₂) hr
  have hrow : (((2:ℝ)^(4*L^2))^2)^r ≤ (((2:ℝ)^(4*L^2))^2)^(2*L) :=
    pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ h₂)) hr
  calc
    _ ≤ (2:ℝ)^1 * (2:ℝ)^(2*L) * ((2:ℝ)^(2*L))^(2*L) *
        (((2:ℝ)^(4*L^2))^2)^(2*L) * ((2:ℝ)^(4*L^2)) := by
      rw [pow_one]
      gcongr
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      apply pow_le_pow_right₀ h₂
      have h1 := Nat.le_self_pow (by decide : 3 ≠ (0:ℕ)) L
      have h2 := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 3)
      nlinarith only [h1, h2, hL]

/-- A factorial determinant loss and the denominator clearing loss together fit
in the cube of the chosen scale. -/
theorem sample_factor {m n : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) (hn : n ≤ 2*m)
    {δ : ℝ} (hd : 0 ≤ δ) :
    2 * ((2*(n+1):ℕ):ℝ) * (Nat.factorial (2*(n+1)) : ℝ) * ((rowSize a)^2)^(2*(n+1)) *
      (rowSize a*δ) ≤ (scale a)^3 * δ := by
  have hl := inputLength_lower a ha
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (row_factor_bound (r := 2*(n+1)) (L := inputLength a) (by omega) (by omega)) hd

end Hinf

end

/-! ## Map -/
section



open Polynomial
namespace Hinf
noncomputable section

private def partAt (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

/-- Realify the sampled complex linear forms, clearing the same denominator
for all entries in a given row. -/
private theorem realify_bound {α : Type} [Fintype α] {n : ℕ}
    (A : α → Fin (n+1) → ℂ) (b : α → Bool)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hb : ∀ i j, ‖A i j‖ ≤ B)
    (hc : ∀ i, ∃ D : ℝ, 1 ≤ D ∧ D ≤ B ∧ ∀ j,
      ∃ x y : ℤ, (D : ℂ) * A i j = (x : ℂ) + (y : ℂ)*Complex.I)
    (hker : ∀ f : Fin (n+1) → ℂ, (∀ i, partAt (b i) (∑ j, f j * A i j) = 0) → f = 0)
    (f : Fin (n+1) → ℂ) (hf : ∀ i, |partAt (b i) (∑ j, f j * A i j)| ≤ δ) :
    ∀ j, ‖f j‖ ≤ 2 * ((2*(n+1):ℕ):ℝ) * (Nat.factorial (2*(n+1)) : ℝ) *
      (B^2)^(2*(n+1)) * (B*δ) := by
  classical
  choose D hD hD' hi using hc
  have hD0 (i : α) : 0 < D i := lt_of_lt_of_le one_pos (hD i)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let K : Matrix α (Fin (n+1) × Bool) ℝ := fun i j =>
    if j.2 then D i * partAt (b i) (A i j.1)
    else D i * partAt (b i) (Complex.I * A i j.1)
  have ki (i : α) (j : Fin (n+1) × Bool) : ∃ z : ℤ, K i j = z := by
    obtain ⟨k,t⟩ := j
    obtain ⟨x,y,hxy⟩ := hi i k
    have h₁ := congrArg Complex.re hxy
    have h₂ := congrArg Complex.im hxy
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re, Complex.add_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.intCast_re, Complex.intCast_im, neg_zero,
      add_zero, zero_add] at h₁ h₂
    cases t <;> cases hb' : b i <;> simp only [K, partAt, hb', Bool.false_eq_true,
      if_true, if_false, Complex.I_mul_re, Complex.I_mul_im, mul_neg, h₁, h₂]
    · exact ⟨x,rfl⟩
    · exact ⟨-y, by simp⟩
    · exact ⟨y,rfl⟩
    · exact ⟨x,rfl⟩
  have kn (i : α) (j : Fin (n+1) × Bool) : |K i j| ≤ B^2 := by
    have hpart (z : ℂ) (hz : ‖z‖ ≤ B) : |D i * partAt (b i) z| ≤ B^2 := by
      have hc' : |partAt (b i) z| ≤ B := by
        unfold partAt
        split
        · exact (Complex.abs_re_le_norm _).trans hz
        · exact (Complex.abs_im_le_norm _).trans hz
      rw [abs_mul, abs_of_pos (hD0 i), sq]
      exact mul_le_mul (hD' i) hc' (abs_nonneg _) hB0
    unfold K
    split
    · exact hpart _ (hb i j.1)
    · exact hpart _ (by rw [norm_mul, Complex.norm_I, one_mul]; exact hb i j.1)
  let F (v : Fin (n+1) × Bool → ℝ) (k : Fin (n+1)) : ℂ := ⟨v (k,true),v (k,false)⟩
  have kv (v : Fin (n+1) × Bool → ℝ) (i : α) :
      ∑ j, K i j * v j = D i * partAt (b i) (∑ j, F v j * A i j) := by
    cases hi' : b i <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, K, partAt, hi', Bool.false_eq_true,
        if_true, if_false, Complex.im_sum, Complex.re_sum, Finset.mul_sum,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.mul_re] <;>
      apply Finset.sum_congr rfl <;> intro k _ <;> dsimp only [F] <;> ring
  have kh (v : Fin (n+1) × Bool → ℝ) (hv : ∀ i, ∑ j, K i j * v j = 0) :
      ∀ j, v j = 0 := by
    have hzero : F v = 0 := hker _ (fun i =>
      (mul_eq_zero.mp ((kv v i).symm.trans (hv i))).resolve_left (hD0 i).ne')
    rintro ⟨j, _|_⟩
    · exact congrArg Complex.im (congrFun hzero j)
    · exact congrArg Complex.re (congrFun hzero j)
  let v (j : Fin (n+1) × Bool) : ℝ := partAt j.2 (f j.1)
  have hF : F v = f := by funext j; rfl
  have kvb (i : α) : |∑ j, K i j * v j| ≤ B*δ := by
    rw [kv, hF, abs_mul, abs_of_pos (hD0 i)]
    exact mul_le_mul (hD' i) (hf i) (abs_nonneg _) hB0
  have hbound := int_matrix_bound K ki kh (one_le_pow₀ hB) (mul_nonneg hB0 hδ) kn v kvb
  have hcard : Fintype.card (Fin (n+1) × Bool) = 2*(n+1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [hcard] at hbound
  intro j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (hbound (j,true)) (hbound (j,false))).trans_eq ?_
  ring


/-- A simultaneous coefficient estimate for two types of sampling. The phase
system fixes the real part of the leading coefficient and the imaginary
part at each weighted evaluation. The other system observes both parts of
each weighted evaluation. -/
theorem sample_bound {n : ℕ} {Z : Finset ℂ} (Y : ℂ → ℂ) (fixTop : Bool)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hu : ∀ p ∈ Z, ‖p‖ = 1)
    (hy : ∀ p ∈ Z, ‖Y p‖ ≤ B)
    (hc : ∀ p ∈ Z, ∃ D : ℝ, 1 ≤ D ∧ D ≤ B ∧ ∀ k : ℕ, k ≤ n →
      ∃ x y : ℤ, (D:ℂ)*(p^k*Y p)=(x:ℂ)+(y:ℂ)*Complex.I)
    (hker : ∀ P : ℂ[X], P.natDegree ≤ n → (∀ p ∈ Z, (P.eval p * Y p).im = 0) →
      (fixTop = true → (P.coeff n).re = 0) →
      (fixTop = false → ∀ p ∈ Z, (P.eval p * Y p).re = 0) → P = 0)
    (P : ℂ[X]) (hP : P.natDegree ≤ n) (him : ∀ p ∈ Z, |(P.eval p * Y p).im| ≤ δ)
    (ht : fixTop = true → |(P.coeff n).re| ≤ δ)
    (hre : fixTop = false → ∀ p ∈ Z, |(P.eval p * Y p).re| ≤ δ) :
    ∀ k : ℕ, k ≤ n → ‖P.coeff k‖ ≤ 2 * ((2*(n+1):ℕ):ℝ) *
      (Nat.factorial (2*(n+1)) : ℝ) * (B^2)^(2*(n+1)) * (B*δ) := by
  classical
  let A : Option (↥Z × Bool) → Fin (n+1) → ℂ
    | none, j => if fixTop then if j = Fin.last n then 1 else 0 else 0
    | some i, j => i.1.val ^ j.val * Y i.1.val
  let b : Option (↥Z × Bool) → Bool
    | none => true
    | some i => if fixTop then false else i.2
  have hb (i : Option (↥Z × Bool)) (j : Fin (n+1)) : ‖A i j‖ ≤ B := by
    cases i with
    | none =>
      simp only [A]
      split_ifs <;> simp only [norm_zero, norm_one] <;> first | exact hB | exact zero_le_one.trans hB
    | some i =>
      simp only [A, norm_mul, norm_pow, hu _ i.1.property, one_pow, one_mul]
      exact hy _ i.1.property
  have hci (i : Option (↥Z × Bool)) :
      ∃ D : ℝ, 1 ≤ D ∧ D ≤ B ∧ ∀ j, ∃ x y : ℤ,
        (D:ℂ) * A i j = (x:ℂ) + (y:ℂ)*Complex.I := by
    cases i with
    | none =>
      refine ⟨1,le_rfl,hB,?_⟩
      intro j
      simp only [A]
      split_ifs
      · exact ⟨1,0,by simp⟩
      · exact ⟨0,0,by simp⟩
      · exact ⟨0,0,by simp⟩
    | some i =>
      obtain ⟨D,h₁,h₂,h₃⟩ := hc _ i.1.property
      exact ⟨D,h₁,h₂,fun j => h₃ j.val (Nat.le_of_lt_succ j.isLt)⟩
  have he (f : Fin (n+1) → ℂ) (p : ↥Z) (s : Bool) :
      ∑ j, f j * A (some (p,s)) j = (polyOf f).eval p.val * Y p.val := by
    simp only [A, polyOf_eval, Finset.sum_mul, mul_assoc]
  have he' (f : Fin (n+1) → ℂ) (h : fixTop = true) :
      ∑ j, f j * A none j = (polyOf f).coeff n := by
    have hl := polyOf_coeff f (Fin.last n)
    rw [Fin.val_last] at hl
    simp [A, h, mul_ite, hl]
  have hk (f : Fin (n+1) → ℂ) (hf : ∀ i, partAt (b i) (∑ j, f j * A i j) = 0) :
      f = 0 := by
    apply polyOf_zero
    apply hker _ (polyOf_degree f)
    · intro p hp
      have h := hf (some (⟨p,hp⟩,false))
      rw [he] at h
      simpa only [partAt, b, ite_self, Bool.false_eq_true, if_false] using h
    · intro h
      have h₁ := hf none
      rw [he' f h] at h₁
      exact h₁
    · intro h p hp
      have h₁ := hf (some (⟨p,hp⟩,true))
      rw [he] at h₁
      simpa only [partAt, b, h, Bool.false_eq_true, if_false, if_true] using h₁
  let f : Fin (n+1) → ℂ := fun j => P.coeff j.val
  have hfp : polyOf f = P := polyOf_reconstruct hP
  have hf (i : Option (↥Z × Bool)) : |partAt (b i) (∑ j, f j * A i j)| ≤ δ := by
    match i with
    | none =>
      cases hfix : fixTop
      · simpa [A, hfix, partAt, b] using hδ
      · rw [he' f hfix, hfp]
        exact ht hfix
    | some (p,s) =>
      rw [he, hfp]
      by_cases hfix : fixTop = true
      · simpa only [b, partAt, hfix, if_true, Bool.false_eq_true, if_false] using him _ p.property
      · simp only [b, partAt, if_neg hfix]
        split
        · exact hre (Bool.eq_false_iff.mpr hfix) _ p.property
        · exact him _ p.property
  intro k hk'
  exact realify_bound A b hB hδ hb hci hk f hf ⟨k, Nat.lt_succ_of_le hk'⟩

end
end Hinf

end

/-! ## Interp -/
section




open Polynomial
namespace Hinf

/-- An integer determinant estimate for ordinary interpolation on the phase sites. -/
theorem eval_sample_bound {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {P : ℂ[X]} (hP : P.natDegree ≤ m) {δ : ℝ} (hd : 0 ≤ δ)
    (he : ∀ p ∈ phaseSites m, ‖P.eval p‖ ≤ δ) :
    ∀ k : ℕ, k ≤ m → ‖P.coeff k‖ ≤ (scale a)^3 * δ := by
  have hc (p : ℂ) (hp : p ∈ phaseSites m) :
      ∃ D : ℝ, 1 ≤ D ∧ D ≤ rowSize a ∧ ∀ k : ℕ, k ≤ m →
        ∃ x y : ℤ, (D:ℂ)*(p^k*1) = (x:ℂ)+(y:ℂ)*Complex.I := by
    obtain ⟨D,hD,hD',h⟩ := site_clear a ha p hp
    refine ⟨D,hD,hD',?_⟩
    intro k hk
    rw [mul_one]
    exact (h k (by omega)).1
  intro k hk
  apply le_trans _ (sample_factor a ha (show m ≤ 2*m by omega) hd)
  refine sample_bound (n := m) (Z := phaseSites m) (fun _ => 1) false (rowSize_one_le a)
    hd phaseSites_unit (fun _ _ => by rw [norm_one]; exact rowSize_one_le a) hc ?_
    P hP ?_ (by simp) ?_ k hk
  · intro R hR him _ hre
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R (phaseSites m)
    · intro p hp
      exact Complex.ext (by simpa using hre rfl p hp) (by simpa using him p hp)
    · have := phaseSites_card m
      omega
  · intro p hp
    rw [mul_one]
    exact (Complex.abs_im_le_norm _).trans (he p hp)
  · intro _ p hp
    rw [mul_one]
    exact (Complex.abs_re_le_norm _).trans (he p hp)

/-- Joint coefficient normalization forces a visible value at a phase site. -/
theorem large_sample {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {f g : Fin (m+1) → ℂ} (hfg : ‖(f,g)‖ = 1) :
    ∃ p ∈ phaseSites m, 1/(scale a)^4 ≤ ‖(polyOf f).eval p‖ ∨
      1/(scale a)^4 ≤ ‖(polyOf g).eval p‖ := by
  by_contra! h
  have hM := (scale_bounds a ha).1
  have hM1 : 1 < scale a := by linarith
  have hM0 : 0 < scale a := by linarith
  have hsmall : (scale a)^3 * (1/(scale a)^4) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hM1 (by decide)
  have hnorm (F : Fin (m+1) → ℂ)
      (he : ∀ p ∈ phaseSites m, ‖(polyOf F).eval p‖ < 1/(scale a)^4) :
      ‖F‖ < 1 := by
    apply (pi_norm_lt_iff one_pos).mpr
    intro i
    rw [← polyOf_coeff F i]
    exact (eval_sample_bound ha (polyOf_degree F) (by positivity : 0 ≤ 1/(scale a)^4)
      (fun p hp => (he p hp).le) i.val (Nat.le_of_lt_succ i.isLt)).trans_lt hsmall
  have h1 : ‖(f,g)‖ < 1 := by
    rw [Prod.norm_def]
    exact max_lt (hnorm f fun p hp => (h p hp).1) (hnorm g fun p hp => (h p hp).2)
  exact h1.ne hfg

end Hinf

end

/-! ## Homotopy -/
section








open Polynomial Set Metric
open scoped NNReal

namespace Hinf
noncomputable section

/-- A monic polynomial of degree n admits an ordered list of n roots, allowing repeats. -/
theorem monic_root_list {n : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree = n) :
    ∃ r : Fin n → ℂ, P = ∏ i, (X - C (r i)) := by
  have hc : P.roots.toList.length = n := by
    have hc' := natDegree_eq_card_roots (IsAlgClosed.splits P)
    simpa only [map_id, hd, Multiset.length_toList] using hc'.symm
  rw [← hc]
  refine ⟨P.roots.toList.get, ?_⟩
  apply (eq_prod_roots_of_monic_of_splits_id hm (IsAlgClosed.splits P)).trans
  let f : ℂ → ℂ[X] := fun a => X - C a
  change (P.roots.map f).prod = ∏ i, (f ∘ P.roots.toList.get) i
  rw [← Fin.prod_ofFn, ← List.map_ofFn, List.ofFn_get, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList]

private theorem cluster_perm {n : ℕ} {x y : Fin n → ℂ}
    (heq : ∀ z : ℂ, (∏ j, (z-x j)) = ∏ j, (z-y j)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, y (e i) = x i := by
  classical
  have hpoly : (∏ i, (X - C (x i))) = ∏ i, (X - C (y i)) := by
    apply Polynomial.funext
    intro z
    simpa only [eval_prod, eval_sub, eval_X, eval_C] using heq z
  have hm (v : Fin n → ℂ) :
      (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := by
    rw [roots_prod _ _ (monic_prod_X_sub_C v _).ne_zero]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  have hcard (z : ℂ) : Fintype.card {i // x i = z} = Fintype.card {i // y i = z} := by
    have hc := congrArg (Multiset.count z) ((hm x).symm.trans ((congrArg roots hpoly).trans (hm y)))
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Multiset.count_map, eq_comm (a := z), ← Finset.filter_val, Finset.card] using hc
  let e (z : ℂ) := Fintype.equivOfCardEq (hcard z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private abbrev UnitTime := Set.Icc (0:ℝ) 1

private def qmonic {n : ℕ} (x : Fin n → ℂ) : ℂ[X] := ∏ i, (X - C (x i))

private theorem qmonic_deg {n : ℕ} (x : Fin n → ℂ) : (qmonic x).natDegree = n := by
  rw [qmonic, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  simp

private theorem qmonic_coeff {n : ℕ} (x : Fin n → ℂ) : (qmonic x).coeff n = 1 := by
  have hh : (qmonic x).Monic := monic_prod_X_sub_C _ _
  simpa only [qmonic_deg] using hh.coeff_natDegree

private def qsegment {n : ℕ} (r w : Fin n → ℂ) (t : UnitTime) : ℂ[X] :=
  qmonic r + C (t.val : ℂ) * (qmonic w - qmonic r)

private theorem qsegment_deg {n : ℕ} (r w : Fin n → ℂ) (t : UnitTime) :
    (qsegment r w t).Monic ∧ (qsegment r w t).natDegree = n := by
  have hc : (qsegment r w t).coeff n = 1 := by
    simp only [qsegment, coeff_add, coeff_C_mul, coeff_sub, qmonic_coeff,
      sub_self, mul_zero, add_zero]
  have hd : (qsegment r w t).natDegree ≤ n := by
    unfold qsegment
    exact natDegree_add_le _ _ |>.trans (max_le (qmonic_deg r).le ((natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (qmonic_deg w).le (qmonic_deg r).le))))
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hc ▸ one_ne_zero)⟩

private def qbound {n : ℕ} (r w : Fin n → ℂ) : ℝ≥0 :=
  (∑ k ∈ Finset.range n, (‖(qmonic r).coeff k‖₊ +
    ‖(qmonic w).coeff k - (qmonic r).coeff k‖₊)) + 1

private theorem qsegment_bound {n : ℕ} (r w : Fin n → ℂ) (t : UnitTime) :
    (qsegment r w t).cauchyBound ≤ qbound r w := by
  obtain ⟨hm,hd⟩ := qsegment_deg r w t
  have ht : ‖(t.val:ℂ)‖₊ ≤ 1 := by
    change ‖(t.val:ℂ)‖ ≤ (1:ℝ)
    rw [Complex.norm_of_nonneg t.property.1]
    exact t.property.2
  rw [cauchyBound, qbound, hm.leadingCoeff, nnnorm_one, div_one, hd]
  refine add_le_add_right ?_ _
  apply Finset.sup_le
  intro k hk
  rw [qsegment, coeff_add, coeff_C_mul, coeff_sub]
  refine (nnnorm_add_le _ _).trans ?_
  rw [nnnorm_mul]
  exact (add_le_add (le_refl _) (mul_le_of_le_one_left (zero_le _) ht)).trans
    (Finset.single_le_sum (f := fun j => ‖(qmonic r).coeff j‖₊ +
       ‖(qmonic w).coeff j - (qmonic r).coeff j‖₊) (fun _ _ => zero_le _) hk)


private def qp {n : ℕ} (v : Fin n → ℂ) (z : ℂ) : ℂ := ∏ j, (z - v j)

private theorem qsegment_eval {n : ℕ} (r w : Fin n → ℂ) (t : UnitTime) (z : ℂ) :
    (qsegment r w t).eval z = qp r z + (t.val:ℂ) * (qp w z - qp r z) := by
  simp only [qsegment, qmonic, eval_add, eval_mul, eval_C, eval_sub,
    eval_prod, eval_X, qp]

private abbrev clusterPoint {n : ℕ} (r w : Fin n → ℂ) :=
  ↥(Metric.closedBall (0:ℂ) (qbound r w))

private abbrev clusterListing {n : ℕ} (r w : Fin n → ℂ) := Fin n → clusterPoint r w

private def clusterRoots {n : ℕ} (r w : Fin n → ℂ) :
    Set (UnitTime × clusterListing r w) :=
  {s | ∀ z : ℂ, qp (fun j => (s.2 j).val) z =
      qp r z + (s.1.val:ℂ) * (qp w z - qp r z)}

private theorem cluster_exists {n : ℕ} (r w : Fin n → ℂ) (t : UnitTime) :
    ∃ x : clusterListing r w, (t,x) ∈ clusterRoots r w := by
  obtain ⟨hm, hd⟩ := qsegment_deg r w t
  obtain ⟨v, hv⟩ := monic_root_list hm hd
  have he (z : ℂ) : (qsegment r w t).eval z = qp v z := by
    rw [hv]
    simp only [qp, eval_prod, eval_sub, eval_X, eval_C]
  have hb (i : Fin n) : v i ∈ Metric.closedBall (0:ℂ) (qbound r w) := by
    have hz : (qsegment r w t).IsRoot (v i) := by
      rw [IsRoot.def, he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hm.ne_zero).le.trans
      (qsegment_bound r w t))
  exact ⟨fun i => ⟨v i, hb i⟩, fun z => (he z).symm.trans (qsegment_eval r w t z)⟩

private theorem cluster_closed {n : ℕ} (r w : Fin n → ℂ) : IsClosed (clusterRoots r w) := by
  rw [clusterRoots, setOf_forall]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact continuous_finset_prod _ fun i _ => continuous_const.sub
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  · exact continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst)).mul continuous_const)

private theorem cluster_avoid {n : ℕ} (r w : Fin n → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : ∀ i j, r i ≠ r j → 2*ρ ≤ ‖r i-r j‖)
    (hclose : ∀ i z, ‖z - r i‖ = ρ → ‖qp w z - qp r z‖ < ρ^n)
    {t : UnitTime} {x : clusterListing r w} (hx : (t,x) ∈ clusterRoots r w) (i j : Fin n) :
    ‖(x j).val - r i‖ ≠ ρ := by
  intro he
  have hlo : ρ^n ≤ ‖qp r (x j).val‖ := by
    rw [qp, norm_prod]
    have hmain (k : Fin n) : ρ ≤ ‖(x j).val - r k‖ := by
      by_cases h : r i = r k
      · rw [← h, he]
      have ht := norm_sub_le_norm_sub_add_norm_sub (r i) (x j).val (r k)
      rw [norm_sub_rev (r i) (x j).val, he] at ht
      linarith only [ht,hsep i k h]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod (s := Finset.univ) (f := fun _ => ρ)
        (fun _ _ => hρ.le) (fun k _ => hmain k)
  have hroot := hx (x j).val
  have hz : qp (fun k => (x k).val) (x j).val = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [hz] at hroot
  have hq := eq_neg_of_add_eq_zero_left hroot.symm
  rw [hq, norm_neg, norm_mul, Complex.norm_of_nonneg t.property.1] at hlo
  exact (not_lt_of_ge (hlo.trans (mul_le_of_le_one_left (norm_nonneg _) t.property.2)))
      (hclose i _ he)


private def nearCondition {n : ℕ} (r w : Fin n → ℂ) (ρ : ℝ) :
    Set (UnitTime × clusterListing r w) :=
  {s | ∃ e : Equiv.Perm (Fin n), ∀ i, ‖(s.2 (e i)).val - r i‖ ≤ ρ}

private def farCondition {n : ℕ} (r w : Fin n → ℂ) (ρ : ℝ) :
    Set (UnitTime × clusterListing r w) :=
  {s | ∀ e : Equiv.Perm (Fin n), ∃ i, ρ ≤ ‖(s.2 (e i)).val - r i‖}

private theorem near_closed {n : ℕ} (r w : Fin n → ℂ) (ρ : ℝ) :
    IsClosed (nearCondition r w ρ) := by
  rw [nearCondition, setOf_exists]
  refine isClosed_iUnion_of_finite fun e => ?_
  rw [setOf_forall]
  exact isClosed_iInter fun i => isClosed_le
    ((continuous_subtype_val.comp ((continuous_apply (e i)).comp continuous_snd)).sub
      continuous_const).norm continuous_const

private theorem far_closed {n : ℕ} (r w : Fin n → ℂ) (ρ : ℝ) :
    IsClosed (farCondition r w ρ) := by
  rw [farCondition, setOf_forall]
  refine isClosed_iInter fun e => ?_
  rw [setOf_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
    ((continuous_subtype_val.comp ((continuous_apply (e i)).comp continuous_snd)).sub
      continuous_const).norm

private theorem cover_cluster {n : ℕ} (r w : Fin n → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : ∀ i j, r i ≠ r j → 2*ρ ≤ ‖r i-r j‖)
    (hclose : ∀ i z, ‖z - r i‖ = ρ → ‖qp w z - qp r z‖ < ρ^n) :
    (Prod.fst '' (clusterRoots r w ∩ nearCondition r w ρ))ᶜ =
      Prod.fst '' (clusterRoots r w ∩ farCondition r w ρ) := by
  ext t
  constructor
  · intro hn
    obtain ⟨x,hx⟩ := cluster_exists r w t
    refine ⟨(t,x), ⟨hx,?_⟩,rfl⟩
    intro e
    by_contra! h
    exact hn ⟨(t,x),⟨hx,⟨e,fun i => (h i).le⟩⟩,rfl⟩
  · rintro ⟨⟨t,y⟩,⟨hy,hfar⟩,rfl⟩
    rintro ⟨⟨s,x⟩,⟨hx,e,hnear⟩,hst⟩
    change s = t at hst
    subst s
    obtain ⟨g,hg⟩ := cluster_perm (x := fun j => (x j).val) (y := fun j => (y j).val)
      (fun z => (hx z).trans (hy z).symm)
    obtain ⟨i,hi⟩ := hfar (e.trans g)
    change ρ ≤ ‖(y (g (e i))).val - r i‖ at hi
    rw [hg (e i)] at hi
    exact cluster_avoid r w hρ hsep hclose hx i (e i) (le_antisymm (hnear i) hi)

/-- Following the straight path of monic polynomials, no root can meet a cluster
boundary. Ordered root lists stay in a common compact set. Successful matchings
and their complements therefore have closed images in the parameter interval.
Connectedness carries a bijection of root occurrences from time zero to time one. -/
theorem homotopy_match {n : ℕ} (r w : Fin n → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hsep : ∀ i j, r i ≠ r j → 2*ρ ≤ ‖r i-r j‖)
    (hclose : ∀ i z, ‖z - r i‖ = ρ → ‖(∏ j, (z-w j)) - ∏ j, (z-r j)‖ < ρ^n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, ‖w (e i) - r i‖ < ρ := by
  letI : CompactSpace (clusterPoint r w) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A := Prod.fst '' (clusterRoots r w ∩ nearCondition r w ρ)
  have hA : IsClopen A := by
    refine ⟨isClosedMap_fst_of_compactSpace _ ((cluster_closed r w).inter (near_closed r w ρ)),
      isClosed_compl_iff.mp ?_⟩
    unfold A
    rw [cover_cluster r w hρ hsep hclose]
    exact isClosedMap_fst_of_compactSpace _ ((cluster_closed r w).inter (far_closed r w ρ))
  have hex : A.Nonempty := by
    let t₀ : UnitTime := ⟨0, le_rfl, zero_le_one⟩
    obtain ⟨x,hx⟩ := cluster_exists r w t₀
    have hstart (z : ℂ) : qp r z = qp (fun j => (x j).val) z := by
      rw [hx z]
      simp [t₀]
    obtain ⟨e, he⟩ := cluster_perm (x := r) (y := fun j => (x j).val) hstart
    refine ⟨t₀, (t₀,x), ⟨hx,⟨e,fun i => ?_⟩⟩,rfl⟩
    change ‖(x (e i)).val - r i‖ ≤ ρ
    rw [he i, sub_self, norm_zero]
    exact hρ.le
  let t₁ : UnitTime := ⟨1, zero_le_one, le_rfl⟩
  have hend : t₁ ∈ A := (hA.eq_univ hex).symm ▸ Set.mem_univ _
  obtain ⟨⟨s,x⟩,⟨hx,e,hnear⟩,hs⟩ := hend
  change s = t₁ at hs
  subst s
  have hfinal (z : ℂ) : qp (fun j => (x j).val) z = qp w z := by
    rw [hx z]
    simp [t₁]
  obtain ⟨g,hg⟩ := cluster_perm (x := fun j => (x j).val) (y := w) hfinal
  refine ⟨e.trans g, fun i => ?_⟩
  rw [Equiv.trans_apply, hg (e i)]
  exact lt_of_le_of_ne (hnear i) (cluster_avoid r w hρ hsep hclose hx i (e i))

end
end Hinf

end

/-! ## Separation -/
section


open Polynomial
namespace Hinf

/-- A copy of each input root and one additional zero for each index. -/
noncomputable def designRoot {m : ℕ} (a : Fin m → ℕ) : Fin m ⊕ Fin m → ℂ :=
  Sum.elim (fun i => (shift (a i : ℝ) : ℂ)) (fun _ => 0)

private theorem w_ge_one {m : ℕ} (a : Fin m → ℕ) :
    1 ≤ weight (fun i => (a i : ℝ)) := by
  unfold weight
  simpa only [Finset.prod_const_one] using Finset.prod_le_prod (s := Finset.univ)
    (f := fun _ : Fin m => (1:ℝ)) (g := fun i => (a i : ℝ)+1)
    (fun _ _ => zero_le_one) (fun i _ => le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem w_member {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    (a j:ℝ) + 1 ≤ weight (fun i => (a i : ℝ)) := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (f := fun i => if j=i then (a i:ℝ)+1 else 1) (g := fun i => (a i:ℝ)+1)
    (fun i _ => by
      change 0 ≤ (if j = i then (a i : ℝ) + 1 else 1)
      split <;> positivity)
    (fun i _ => by
      change (if j = i then (a i : ℝ) + 1 else 1) ≤ (a i : ℝ) + 1
      split
      · exact le_rfl
      · exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  simpa [weight] using h

private theorem root_slack (x : ℝ) (hx : 0 < x+1) :
    1/(x+1) ≤ 1 - shift x := by
  rw [shift, div_le_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne']
  linarith

private theorem distinct_shifts {x y : ℕ} {M : ℝ} (hM : 100 ≤ M)
    (hx : (x:ℝ)+1 ≤ M) (hy : (y:ℝ)+1 ≤ M) (hxy : x ≠ y) :
    2*(1/M^6) ≤ ‖(shift (x:ℝ) : ℂ) - (shift (y:ℝ) : ℂ)‖ := by
  have hd : 1 ≤ |(x:ℝ)-(y:ℝ)| := by
    rcases lt_or_gt_of_ne hxy with hl|hl
    · have h : (x:ℝ)+1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt hl
      exact le_trans (by linarith only [h]) (neg_le_abs _)
    · have h : (y:ℝ)+1 ≤ x := by exact_mod_cast Nat.succ_le_of_lt hl
      exact le_trans (by linarith only [h]) (le_abs_self _)
  have hx0 : 0 < (x:ℝ)+1 := by positivity
  have hy0 : 0 < (y:ℝ)+1 := by positivity
  have h : shift x - shift y =
      2*((x:ℝ)-(y:ℝ))/(((x:ℝ)+1)*((y:ℝ)+1)) := by
    unfold shift
    field_simp
    ring
  have hl : 1 ≤ M := by linarith
  have hle : ((x:ℝ)+1)*((y:ℝ)+1) ≤ M^6 := by
    exact (mul_le_mul hx hy hy0.le (zero_le_one.trans hl)).trans
      (show M*M ≤ M^6 by rw [← pow_two]; exact pow_le_pow_right₀ hl (by decide))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h, abs_div,
    abs_of_pos (mul_pos hx0 hy0), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_one_div]
  exact div_le_div₀ (by positivity) (by linarith only [hd]) (mul_pos hx0 hy0) hle

theorem design_separation {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M) (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M) :
    (∀ i j, designRoot a i ≠ designRoot a j → 2*(1/M^6) ≤ ‖designRoot a i-designRoot a j‖) ∧
    (∀ i, ‖designRoot a i‖ + 1/M^6 ≤ 1) := by
  have hw : weight (fun i => (a i:ℝ)) ≤ M := by
    simpa using (pow_le_pow_right₀ (w_ge_one a) (show 1 ≤ 4 by decide)).trans hA
  have repr (i : Fin m ⊕ Fin m) :
      ∃ x : ℕ, 1 ≤ x ∧ (x:ℝ)+1 ≤ M ∧ designRoot a i = (shift (x:ℝ) : ℂ) := by
    cases i with
    | inl j => exact ⟨a j,ha j,(w_member a j).trans hw,rfl⟩
    | inr j => exact ⟨1,le_rfl,by norm_num; linarith,by simp [designRoot,shift]⟩
  constructor
  · intro i j hij
    obtain ⟨x,_,hx,hxi⟩ := repr i
    obtain ⟨y,_,hy,hyj⟩ := repr j
    rw [hxi,hyj] at hij ⊢
    exact distinct_shifts hM hx hy (fun h => hij (by rw [h]))
  · intro i
    obtain ⟨x,hx,hx',hxi⟩ := repr i
    have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast hx
    have hl : 1 ≤ M := by linarith
    have hle : (x:ℝ)+1 ≤ M^6 :=
      hx'.trans (by simpa using pow_le_pow_right₀ hl (show 1 ≤ 6 by decide))
    have hg := (one_div_le_one_div_of_le (by positivity) hle).trans
      (root_slack x (by positivity))
    rw [hxi, Complex.norm_of_nonneg (shift_range hx1).1]
    linarith only [hg]

private theorem site_product_bounds {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {p : ℂ} (hp : ‖p‖ = 1) :
    1 / weight (fun i => (a i:ℝ)) ≤ ‖siteProduct (fun i => (a i:ℝ)) p‖ ∧
    ‖siteProduct (fun i => (a i:ℝ)) p‖ ≤ weight (fun i => (a i:ℝ)) := by
  have ha' (i : Fin m) : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
  refine ⟨?_, siteProduct_le_weight ha' hp⟩
  rw [siteProduct, norm_prod, weight]
  calc
    _ = ∏ i, (1:ℝ)/((a i:ℝ)+1) := by rw [Finset.prod_div_distrib, Finset.prod_const_one]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun i _ => by positivity) ?_
      intro i _
      apply (root_slack (a i) (by positivity)).trans
      have h := norm_sub_norm_le p (shift (a i:ℝ) : ℂ)
      rwa [hp, Complex.norm_of_nonneg (shift_range (ha' i)).1] at h

/-- The design polynomial has controlled modulus in both directions on the circle. -/
theorem design_norms {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M) (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    {p : ℂ} (hp : ‖p‖ = 1) :
    1/M ≤ ‖(designPoly a).eval p‖ ∧ ‖(designPoly a).eval p‖ ≤ M := by
  have hw : weight (fun i => (a i:ℝ)) ≤ M := by
    simpa using (pow_le_pow_right₀ (w_ge_one a) (show 1 ≤ 4 by decide)).trans hA
  obtain ⟨h₁,h₂⟩ := site_product_bounds ha hp
  rw [design_eval, norm_mul, norm_pow, hp, one_pow, one_mul]
  have hm : 0 < M := by linarith
  have hlo : 1/M ≤ 1/weight (fun i => (a i:ℝ)) :=
    (div_le_div_iff₀ hm (one_pos.trans_le (w_ge_one a))).mpr (by simpa using hw)
  exact ⟨hlo.trans h₁,h₂.trans hw⟩

/-- Every point in an allowed segment obeys the same envelope. -/
theorem segment_norms {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M) (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    {p v : ℂ} (hp : ‖p‖ = 1) (hv : siteSet (fun i => (a i : ℝ)) p v) :
    1/M ≤ ‖v‖ ∧ ‖v‖ ≤ M := by
  have hm : 1 ≤ M := by linarith
  unfold siteSet at hv
  split at hv
  · rw [hv, norm_pow, hp, one_pow]
    exact ⟨(div_le_one (one_pos.trans_le hm)).mpr hm,hm⟩
  obtain ⟨t, ht, ht', rfl⟩ := hv
  let A := weight (fun i => (a i:ℝ))
  have h1 : 1 ≤ A := w_ge_one a
  have hpos : 0 < A := one_pos.trans_le h1
  have h₃ : A^3 ≤ M := (pow_le_pow_right₀ h1 (show 3 ≤ 4 by decide)).trans hA
  have ht₀ : 1 / A^2 ≤ t := (div_le_iff₀ (by positivity : 0 < A^2)).mpr ht
  have htpos : 0 ≤ t := le_trans (by positivity) ht₀
  obtain ⟨hl,hu⟩ := site_product_bounds ha hp
  rw [norm_mul, Complex.norm_of_nonneg htpos]
  constructor
  · calc
      1/M ≤ 1/A^3 := one_div_le_one_div_of_le (by positivity) h₃
      _ = 1/A^2 * (1/A) := by rw [one_div_mul_one_div, ← pow_succ]
      _ ≤ _ := mul_le_mul ht₀ hl (by positivity) htpos
  · calc
      _ ≤ A^2*A := mul_le_mul ht' hu (norm_nonneg _) (sq_nonneg A)
      _ ≤ M := by rw [← pow_succ]; exact h₃

end Hinf

end

/-! ## Match -/
section



open Polynomial
namespace Hinf

/-- Normalize a polynomial with prescribed leading coefficient and list all its
roots according to the disjoint design disks, including repeats. -/
theorem match_design {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M) (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    {U : ℂ[X]} {c : ℂ} (hc : c ≠ 0) (hdeg : U.natDegree ≤ 2*m)
    (hlead : U.coeff (2*m) = c)
    (hclose : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖U.eval z - c * (designPoly a).eval z‖ < ‖c‖ * (1/M^6)^(2*m)) :
    ∃ w : Fin m ⊕ Fin m → ℂ, U = C c * ∏ i, (X - C (w i)) ∧
      (∀ i, ‖w (.inl i) - (shift (a i : ℝ) : ℂ)‖ < 1 / M^6) ∧
      (∀ i, ‖w (.inr i)‖ < 1/M^6) := by
  let V := C c⁻¹ * U
  have hVdeg : V.natDegree ≤ 2*m := (natDegree_C_mul_le _ _).trans hdeg
  have hVtop : V.coeff (2*m) = 1 := by
    unfold V
    rw [coeff_C_mul, hlead, inv_mul_cancel₀ hc]
  have hu : U = C c * V := by
    unfold V
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  obtain ⟨y,hy⟩ := monic_root_list (monic_of_natDegree_le_of_coeff_eq_one (2*m) hVdeg hVtop)
    (natDegree_eq_of_le_of_coeff_ne_zero hVdeg (by rw [hVtop]; exact one_ne_zero))
  let e : Fin (2*m) ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq (by simp [two_mul])
  let r : Fin (2*m) → ℂ := fun i => designRoot a (e i)
  have hR : designPoly a = ∏ i, (X - C (r i)) := by
    refine Eq.trans ?_ (e.prod_comp (fun j => X - C (designRoot a j))).symm
    rw [Fintype.prod_sum_type]
    simp [designPoly, designRoot, mul_comm]
  obtain ⟨hsep,hdisk⟩ := design_separation ha hM hA
  have hMpos : 0 < M := by linarith
  have hρ : 0 < 1/M^6 := by positivity
  have hsmall (i : Fin (2*m)) (z : ℂ) (hz : ‖z - r i‖ = 1/M^6) :
      ‖(∏ j, (z - y j)) - ∏ j, (z - r j)‖ < (1/M^6)^(2*m) := by
    have hz' : ‖z‖ ≤ 1 := by
      have h := norm_sub_le_norm_sub_add_norm_sub z (r i) 0
      rw [sub_zero, sub_zero, hz, add_comm] at h
      exact h.trans (hdisk (e i))
    have h := hclose z hz'
    rw [hu, hy, hR, eval_mul, eval_C, eval_prod, eval_prod] at h
    simp only [eval_sub, eval_X, eval_C] at h
    rw [← mul_sub, norm_mul] at h
    exact lt_of_mul_lt_mul_left h (norm_nonneg _)
  obtain ⟨p,hp⟩ := homotopy_match r y hρ (fun i j => hsep (e i) (e j)) hsmall
  let w : Fin m ⊕ Fin m → ℂ := fun j => y (p (e.symm j))
  have hw (j : Fin m ⊕ Fin m) : ‖w j - designRoot a j‖ < 1/M^6 := by
    simpa only [w, r, e.apply_symm_apply] using hp (e.symm j)
  refine ⟨w, ?_, fun i => hw (.inl i), ?_⟩
  · rw [hu, hy]
    exact congrArg (C c * ·) ((e.symm.trans p).prod_comp (fun j => X - C (y j))).symm
  · intro i
    simpa only [designRoot, Sum.elim_inr, sub_zero] using hw (.inr i)

end Hinf

end

/-! ## Ratio -/
section



open Polynomial
namespace Hinf
noncomputable section

/-- Logarithmic change in magnitude between the two real endpoints. -/
private def ratioLog (P : ℂ[X]) : ℝ := Real.log ‖P.eval (-1)‖ - Real.log ‖P.eval 1‖

private def rootLog (z : ℂ) : ℝ := Real.log ‖(-1:ℂ)-z‖ - Real.log ‖(1:ℂ)-z‖

private theorem ratio_take_linear {P J D : ℂ[X]} {t : ℂ}
    (h : P * J = (X - C t) * D) :
    (∃ P', P = (X - C t) * P' ∧ P' * J = D) ∨
    (∃ J', J = (X - C t) * J' ∧ P * J' = D) := by
  have hzero : P.eval t * J.eval t = 0 := by
    rw [← eval_mul, h, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  rcases mul_eq_zero.mp hzero with hp | hj
  · obtain ⟨P', hp'⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hp)
    refine Or.inl ⟨P', hp', ?_⟩
    rw [hp', mul_assoc] at h
    exact mul_left_cancel₀ (X_sub_C_ne_zero t) h
  · obtain ⟨J', hj'⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hj)
    refine Or.inr ⟨J', hj', ?_⟩
    rw [hj', mul_left_comm P] at h
    exact mul_left_cancel₀ (X_sub_C_ne_zero t) h

private theorem ratio_drop {P : ℂ[X]} {t : ℂ}
    (h : ∀ s : ℂ, s = 1 ∨ s = -1 → ((X - C t)*P).eval s ≠ 0) :
    (∀ s : ℂ, s = 1 ∨ s = -1 → P.eval s ≠ 0) ∧
    ratioLog ((X - C t)*P) = rootLog t + ratioLog P := by
  have hv (s : ℂ) (hs : s = 1 ∨ s = -1) : (s-t) ≠ 0 ∧ P.eval s ≠ 0 := by
    have hz := h s hs
    rw [eval_mul, eval_sub, eval_X, eval_C] at hz
    exact mul_ne_zero_iff.mp hz
  have hl (s : ℂ) (hs : s = 1 ∨ s = -1) :
      Real.log ‖((X - C t)*P).eval s‖ = Real.log ‖s-t‖ + Real.log ‖P.eval s‖ := by
    rw [eval_mul, eval_sub, eval_X, eval_C, norm_mul, Real.log_mul
      (norm_ne_zero_iff.mpr (hv s hs).1) (norm_ne_zero_iff.mpr (hv s hs).2)]
  refine ⟨fun s hs => (hv s hs).2, ?_⟩
  rw [ratioLog, hl _ (.inr rfl), hl _ (.inl rfl), rootLog, ratioLog]
  ring

/-- Each occurrence of an approximate root carries a sign. Peeling off
one linear factor at a time also works for repeated roots. -/
private theorem ratio_allocate {ι : Type} [DecidableEq ι] (w : ι → ℂ) {c : ℂ}
    (hc : c ≠ 0) (S : Finset ι) {P J : ℂ[X]}
    (hfact : P * J = C c * ∏ i ∈ S, (X - C (w i)))
    (hP : ∀ s : ℂ, s = 1 ∨ s = -1 → P.eval s ≠ 0)
    (hJ : ∀ s : ℂ, s = 1 ∨ s = -1 → J.eval s ≠ 0) :
    ∃ I ⊆ S, ratioLog P - ratioLog J =
      ∑ i ∈ S, if i ∈ I then rootLog (w i) else -rootLog (w i) := by
  induction S using Finset.induction_on generalizing P J with
  | empty =>
    rw [Finset.prod_empty, mul_one] at hfact
    have hne : P * J ≠ 0 := by rw [hfact]; exact C_ne_zero.mpr hc
    obtain ⟨hp, hj⟩ := mul_ne_zero_iff.mp hne
    have hd := natDegree_mul hp hj
    rw [hfact, natDegree_C] at hd
    obtain ⟨hP₀,hJ₀⟩ := Nat.add_eq_zero.mp hd.symm
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hP₀, eq_C_of_natDegree_eq_zero hJ₀]
    simp [ratioLog]
  | @insert i S hi ih =>
    have h : P * J = (X - C (w i)) * (C c * ∏ j ∈ S, (X - C (w j))) := by
      rw [hfact, Finset.prod_insert hi]; ring
    rcases ratio_take_linear h with ⟨P',hp,h'⟩ | ⟨J',hj,h'⟩
    · subst P
      obtain ⟨hP', he⟩ := ratio_drop hP
      obtain ⟨I, hI, hv⟩ := ih h' hP' hJ
      refine ⟨insert i I, Finset.insert_subset_insert _ hI, ?_⟩
      rw [he, add_sub_assoc, hv, Finset.sum_insert hi, if_pos (Finset.mem_insert_self ..)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp only [Finset.mem_insert, hji, false_or]
    · subst J
      obtain ⟨hJ', he⟩ := ratio_drop hJ
      obtain ⟨I, hI, hv⟩ := ih h' hP hJ'
      have hiI : i ∉ I := fun hei => hi (hI hei)
      refine ⟨I, hI.trans (Finset.subset_insert _ _), ?_⟩
      rw [he, Finset.sum_insert hi, if_neg hiI, ← hv]
      ring


private theorem log_lip {x y B d : ℝ} (hB : 0 < B) (hx : 1 ≤ B*x) (hy : 1 ≤ B*y)
    (hd : |x-y| ≤ d) : |Real.log x - Real.log y| ≤ B*d := by
  have h₀ : 0 ≤ d := (abs_nonneg _).trans hd
  have aux (u v : ℝ) (hu : 1 ≤ B*u) (hv : 1 ≤ B*v) (huv : u-v ≤ d) :
      Real.log u - Real.log v ≤ B*d := by
    have hu₀ : 0 < u := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hu) hB.le
    have hv₀ : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hv) hB.le
    rw [← Real.log_div hu₀.ne' hv₀.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu₀ hv₀)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hv₀]
    nlinarith only [huv, mul_le_mul_of_nonneg_right hv h₀]
  exact abs_sub_le_iff.mpr ⟨aux _ _ hx hy (abs_sub_le_iff.mp hd).1,
    aux _ _ hy hx (abs_sub_le_iff.mp hd).2⟩

private theorem rootLog_error {M a : ℝ} (hM : 100 ≤ M) (ha : 1 ≤ a) (hsize : a+1 ≤ M)
    {z : ℂ} (hz : ‖z - (shift a : ℂ)‖ ≤ 1 / M^6) :
    |rootLog z - Real.log a| ≤ 2 / M^5 := by
  have hM₀ : 0 < M := by linarith
  have ha₀ : 0 < a := by linarith
  have ht : 0 < 1 - shift a := sub_pos.mpr (shift_range ha).2
  have hv : (a+1)*(1-shift a) = 2 := by
    unfold shift
    field_simp
    ring
  have hplus : ‖(1:ℂ) - (shift a : ℂ)‖ = 1 - shift a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg ht.le]
  have hminus : ‖(-1:ℂ) - (shift a : ℂ)‖ = a * (1 - shift a) := by
    rw [show (-1:ℂ) - (shift a : ℂ) = -((1 + shift a : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_of_nonneg (by linarith [(shift_range ha).1] : 0 ≤ 1+shift a)]
    linarith only [hv]
  have h1 : 2 ≤ M * (1 - shift a) := by
    rw [← hv]
    exact mul_le_mul_of_nonneg_right hsize ht.le
  have h2 : 2 ≤ M * (a * (1 - shift a)) :=
    h1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht.le ha) hM₀.le)
  have hsmall : M*(1/M^6) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ M) (show 1 ≤ (6:ℕ) by decide)
  have aux (s : ℂ) (hs : 2 ≤ M*‖s - (shift a:ℂ)‖) :
      |Real.log ‖s-z‖ - Real.log ‖s-(shift a:ℂ)‖| ≤ 1/M^5 := by
    have hdist : |‖s-z‖ - ‖s-(shift a:ℂ)‖| ≤ 1/M^6 := by
      apply (abs_norm_sub_norm_le _ _).trans
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact hz
    have hl : 1 ≤ M*‖s-z‖ := by
      linarith only [hs, hsmall, mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mp hdist).2 hM₀.le]
    apply (log_lip hM₀ hl (by linarith only [hs] : 1 ≤ M*‖s-(shift a:ℂ)‖) hdist).trans
    exact le_of_eq (by field_simp)
  have hn := aux (-1) (by rwa [hminus])
  have hp := aux 1 (by rwa [hplus])
  rw [hminus, Real.log_mul ha₀.ne' ht.ne'] at hn
  rw [hplus] at hp
  rw [rootLog, abs_le, show 2/M^5 = 1/M^5 + 1/M^5 by ring]
  constructor <;> linarith only [(abs_le.mp hn).1, (abs_le.mp hn).2,
    (abs_le.mp hp).1, (abs_le.mp hp).2]

private theorem ratio_endpoint {M : ℝ} (hM : 100 ≤ M) {P J : ℂ[X]}
    (hend : ∀ s : ℂ, s = 1 ∨ s = -1 → 0 < ‖J.eval s‖ ∧
      |‖P.eval s‖ / ‖J.eval s‖ - 1| ≤ 1 / M^4) :
    (∀ s : ℂ, s = 1 ∨ s = -1 → P.eval s ≠ 0) ∧
    (∀ s : ℂ, s = 1 ∨ s = -1 → J.eval s ≠ 0) ∧
    |ratioLog P - ratioLog J| ≤ 4/M^4 := by
  have hsmall : 1/M^4 ≤ 1/2 := by
    have h : M ≤ M^4 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ M) (show 1 ≤ (4:ℕ) by decide)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have aux (s : ℂ) (hs : s = 1 ∨ s = -1) :
      P.eval s ≠ 0 ∧ J.eval s ≠ 0 ∧
      |Real.log ‖P.eval s‖ - Real.log ‖J.eval s‖| ≤ 2/M^4 := by
    obtain ⟨hj, he⟩ := hend s hs
    have hlo : 1 ≤ 2 * (‖P.eval s‖ / ‖J.eval s‖) := by
      linarith only [(abs_le.mp he).1, hsmall]
    have hp : P.eval s ≠ 0 := by
      intro h
      rw [h, norm_zero, zero_div, mul_zero] at hlo
      exact not_le.mpr one_pos hlo
    refine ⟨hp,norm_pos_iff.mp hj,?_⟩
    have h := log_lip (by norm_num : (0:ℝ) < 2) hlo (by norm_num : (1:ℝ) ≤ 2*1) he
    rwa [Real.log_one, sub_zero, Real.log_div (norm_ne_zero_iff.mpr hp) hj.ne',
      mul_one_div] at h
  refine ⟨fun s hs => (aux s hs).1, fun s hs => (aux s hs).2.1, ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (aux 1 (.inl rfl)).2.2
  obtain ⟨hl',hu'⟩ := abs_le.mp (aux (-1) (.inr rfl)).2.2
  rw [ratioLog, ratioLog, abs_le, show 4/M^4 = 2/M^4 + 2/M^4 by ring]
  constructor <;> linarith only [hl,hu,hl',hu']


private theorem subset_bound {m : ℕ} {a : Fin m → ℕ} {M : ℝ}
    (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, b i ≤ (a i:ℝ) + 1)
    (S : Finset (Fin m)) : (∏ i ∈ S, b i) ≤ M := by
  have hweight : 1 ≤ weight (fun i => (a i : ℝ)) := by
    unfold weight
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ))
       (g := fun i => (a i:ℝ)+1) (fun _ _ => zero_le_one) (fun i _ => by simp)
    simpa using h
  have hs : (Finset.univ.filter fun i => i ∈ S) = S := by ext i; simp
  refine le_trans (b := weight (fun i => (a i:ℝ))) ?_ ?_
  · conv_lhs => rw [← hs, Finset.prod_filter]
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
    · split
      · exact hb i
      · exact zero_le_one
    · split
      · exact hle i
      · simp
  · simpa using (pow_le_pow_right₀ hweight (show 1 ≤ 4 by decide)).trans hA

private theorem integer_gap {M : ℝ} {x y : ℕ}
    (hx : 0 < (x:ℝ)) (hy : 0 < (y:ℝ)) (hxM : (x:ℝ) ≤ M) (hyM : (y:ℝ) ≤ M)
    (he : |Real.log (x:ℝ) - Real.log (y:ℝ)| < 1/M) : x = y := by
  have aux (i j : ℕ) (hi : 0 < (i:ℝ)) (hj : 0 < (j:ℝ)) (hjM : (j:ℝ) ≤ M)
      (hij : i < j) : 1/M ≤ Real.log (j:ℝ) - Real.log (i:ℝ) := by
    have hin : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    have h := Real.log_le_sub_one_of_pos (div_pos hi hj)
    rw [Real.log_div hi.ne' hj.ne'] at h
    have hh : (i:ℝ)/j + 1/j ≤ 1 := by
      rw [← add_div, div_le_one hj]
      exact hin
    linarith only [one_div_le_one_div_of_le hj hjM, h, hh]
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (not_le_of_gt he ((aux x y hx hy hyM h).trans (by
      rw [abs_sub_comm]; exact le_abs_self _)))
  · exact h
  · exact False.elim (not_le_of_gt he ((aux y x hy hx hxM h).trans (le_abs_self _)))

private theorem log_sum_products {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    (I : Finset (Fin m ⊕ Fin m)) (b : Fin m ⊕ Fin m → ℝ)
    (hl : ∀ i, b (.inl i) = Real.log (a i:ℝ)) (hr : ∀ i, b (.inr i) = 0) :
    ∃ K : Finset (Fin m), (∑ i, if i ∈ I then b i else -b i) =
      Real.log ((∏ i ∈ K, a i : ℕ):ℝ) - Real.log ((∏ i ∈ Kᶜ, a i : ℕ):ℝ) := by
  let K := Finset.univ.filter (fun i => Sum.inl i ∈ I)
  have hc : (Finset.univ.filter fun i => Sum.inl i ∉ I) = Kᶜ := by
    ext i
    simp [K]
  have hn (i : Fin m) : (a i:ℝ) ≠ 0 := by
    have hi : 1 ≤ (a i:ℝ) := by exact_mod_cast ha i
    linarith
  refine ⟨K, ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hl, hr, neg_zero, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_ite, hc, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    Nat.cast_prod, Nat.cast_prod, Real.log_prod _ _ (fun i _ => hn i),
    Real.log_prod _ _ (fun i _ => hn i)]


private theorem ratio_small {M : ℝ} (hM : 100 ≤ M) {m : ℕ}
    (hm : ((16:ℝ)*m+25)^2 ≤ M) :
    4/M^4 + ((m:ℝ)+m)*(2/M^5) < 1/M := by
  have hM₀ : 0 < M := by linarith
  have hmm : (m:ℝ) ≤ M := by nlinarith only [hm, Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m:ℝ)]
  have hM₂ : 100*M ≤ M^2 := by nlinarith only [mul_le_mul_of_nonneg_right hM hM₀.le]
  have hM₄ : M^2 ≤ M^4 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [show (4:ℝ)/M^4 = (4*M)/M^5 by field_simp,
    show (1:ℝ)/M = M^4/M^5 by field_simp,
    ← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (by positivity : 0 < M^5)]
  linarith only [hM₂,hM₄,hmm,hM₀]

/-- A matched occurrence of a root contributes the signed logarithm of one
input, up to a uniform error. Summed errors are smaller than the separation
between logs of distinct integer products. -/
theorem ratio_split {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M)
    (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    (hm : ((16:ℝ)*m+25)^2 ≤ M)
    {P J : ℂ[X]} {w : Fin m ⊕ Fin m → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hfact : P * J = C c * ∏ i, (X - C (w i)))
    (hleft : ∀ i, ‖w (.inl i) - (shift (a i : ℝ) : ℂ)‖ < 1 / M^6)
    (hright : ∀ i, ‖w (.inr i)‖ < 1 / M^6)
    (hend : ∀ s : ℂ, s = 1 ∨ s = -1 → 0 < ‖J.eval s‖ ∧
      |‖P.eval s‖ / ‖J.eval s‖ - 1| ≤ 1 / M^4) : ProductPartition a := by
  have ha₁ (i : Fin m) : 1 ≤ (a i:ℝ) := by exact_mod_cast ha i
  have ha₀ (i : Fin m) : 0 < (a i:ℝ) := lt_of_lt_of_le one_pos (ha₁ i)
  have hsize (i : Fin m) : (a i:ℝ)+1 ≤ M := by
    simpa using subset_bound hA (fun j => (a j:ℝ)+1) (fun j => by positivity)
      (fun j => le_rfl) {i}
  have hlow (K : Finset (Fin m)) : 0 < ((∏ i ∈ K, a i : ℕ):ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos (fun i _ => ha₀ i)
  have htop (K : Finset (Fin m)) : ((∏ i ∈ K, a i : ℕ):ℝ) ≤ M := by
    rw [Nat.cast_prod]
    exact subset_bound hA (fun j => (a j:ℝ)) (fun j => (ha₀ j).le)
      (fun j => by simp) K
  obtain ⟨hp,hj,hend'⟩ := ratio_endpoint hM hend
  obtain ⟨I,_,hlog⟩ := ratio_allocate w hc Finset.univ hfact hp hj
  let b : Fin m ⊕ Fin m → ℝ := Sum.elim (fun i => Real.log (a i:ℝ)) (fun _ => 0)
  have hb (i : Fin m ⊕ Fin m) : |rootLog (w i) - b i| ≤ 2/M^5 := by
    cases i with
    | inl i => exact rootLog_error hM (ha₁ i) (hsize i) (hleft i).le
    | inr i =>
      have hz : ‖w (.inr i) - (shift 1:ℂ)‖ ≤ 1/M^6 := by
        simpa [shift] using (hright i).le
      simpa [b] using rootLog_error hM (le_refl 1) (by linarith : 1+1 ≤ M) hz
  let signed (f : Fin m ⊕ Fin m → ℝ) (i : Fin m ⊕ Fin m) := if i ∈ I then f i else -f i
  have herr (i : Fin m ⊕ Fin m) :
      |signed (fun j => rootLog (w j)) i - signed b i| ≤ 2/M^5 := by
    unfold signed
    by_cases hi : i ∈ I
    · simpa [hi] using hb i
    · simp only [if_neg hi, neg_sub_neg, abs_sub_comm (b i)]
      exact hb i
  obtain ⟨K,hbK⟩ := log_sum_products ha I b (fun _ => rfl) (fun _ => rfl)
  refine ⟨K, integer_gap (hlow K) (hlow Kᶜ) (htop K) (htop Kᶜ) ?_⟩
  rw [← hbK]
  have hsum : |(ratioLog P - ratioLog J) - ∑ i, signed b i| ≤ ((m:ℝ)+m)*(2/M^5) := by
    rw [hlog]
    change |(∑ i, signed (fun j => rootLog (w j)) i) - ∑ i, signed b i| ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => herr i)).trans
    simp [Fintype.card_sum]
  change |∑ i, signed b i| < _
  apply lt_of_le_of_lt _ (ratio_small hM hm)
  have ht := abs_sub_le (0:ℝ) (ratioLog P - ratioLog J) (∑ i, signed b i)
  rw [zero_sub, abs_neg, zero_sub, abs_neg] at ht
  exact ht.trans (add_le_add hend' hsum)

end
end Hinf

end

/-! ## Real -/
section






namespace Hinf

theorem gap_cost {M : ℝ} (hM : 100 ≤ M) {i j k : ℕ} (h : i+j ≤ k) :
    M^i * (1/M^k) ≤ 1/M^j := by
  have hp : 0 < M := by linarith
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by linarith) h

theorem gap_loss {M : ℝ} (hM : 100 ≤ M) (i : ℕ) :
    2*(1/M^(i+1)) ≤ 1/M^i := by
  have hp : 0 < M := by linarith
  rw [pow_succ, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem gap_mono {M : ℝ} (hM : 100 ≤ M) {i j : ℕ} (h : i ≤ j) :
    1/M^j ≤ 1/M^i := by
  exact one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) h)

theorem gap_push {M x y : ℝ} (hM : 100 ≤ M) (i : ℕ)
    (h : 1/M^i ≤ M*x + y) (hy : y ≤ 1/M^(i+1)) : 1/M^(i+2) ≤ x := by
  have h' : 1/M^(i+1) ≤ M*x := by linarith only [h, hy, gap_loss hM i]
  have hp : 0 < M := by linarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = 1/M^(i+1) := by rw [show i+2 = i+1+1 by omega, pow_succ _ (i+1)]; field_simp
    _ ≤ _ := h'

theorem compare_models {M x y b η : ℝ} (hM : 100 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb₁ : 1/M ≤ b) (hb₂ : b ≤ M)
    (h₁ : x ≤ b*y + η) (h₂ : b*y ≤ x + η)
    (hη : η ≤ 1/M^6) (hz : 1/M^4 ≤ x ∨ 1/M^4 ≤ y) : 1/M^11 ≤ x*y := by
  have hp : 0 < M := by linarith
  rcases hz with h | h
  · have hl : 1/M^6 ≤ y := gap_push hM 4
      (h.trans (h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right hb₂ hy) _)))
      (hη.trans (gap_mono hM (by decide)))
    have hmul := mul_le_mul h hl (by positivity) hx
    refine le_trans (gap_mono hM (show 4+6 ≤ 11 by decide)) ?_
    rw [pow_add, ← one_div_mul_one_div]
    exact hmul
  · have hz' : 1/M^5 ≤ b*y := by
      calc
        _ = (1/M)*(1/M^4) := by rw [one_div_mul_one_div, ← pow_succ']
        _ ≤ _ := mul_le_mul hb₁ h (by positivity) (by linarith [show 0 < 1/M by positivity])
    have hl : 1/M^6 ≤ x := by linarith only [gap_loss hM 5,hz',h₂,hη]
    calc
      _ ≤ 1/M^(6+4) := gap_mono hM (by decide)
      _ = 1/M^6*(1/M^4) := by rw [pow_add,one_div_mul_one_div]
      _ ≤ _ := mul_le_mul hl h (by positivity) hx

theorem lead_lower {M c t e : ℝ} (hM : 100 ≤ M) (hc : 0 ≤ c)
    (ht : t ≤ M) (h : 1/M^11 ≤ c*t + e) (he : e ≤ 1/M^12) :
    1/M^13 ≤ c := by
  apply gap_push hM 11 _ he
  linarith only [h,mul_le_mul_of_nonneg_left ht hc]

theorem endpoint_numeric {M c t e x y η : ℝ} (hM : 100 ≤ M)
    (hc : 1/M^13 ≤ c) (ht : 1/M ≤ t) (he : e ≤ 1/M^15)
    (h : c*t ≤ x*y + e) (hx : x ≤ M) (hy : 0 ≤ y)
    (hxy : |x-y| ≤ η) (hη : η ≤ 1/M^20) :
    0 < y ∧ |x/y-1| ≤ 1/M^4 := by
  have hp : 0 < M := by linarith
  have ht' : 1/M^14 ≤ c*t := by
    calc
      _ = (1/M^13)*(1/M) := by rw [one_div_mul_one_div, ← pow_succ]
      _ ≤ _ := mul_le_mul hc ht (by positivity) ((by positivity : 0 < 1/M^13).le.trans hc)
  have hy' : 1/M^16 ≤ y := gap_push hM 14
    (ht'.trans (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hx hy) _))) he
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy'
  refine ⟨hypos, ?_⟩
  rw [div_sub_one hypos.ne', abs_div, abs_of_pos hypos,div_le_iff₀ hypos]
  calc
    _ ≤ 1/M^20 := hxy.trans hη
    _ = (1/M^4)*(1/M^16) := by rw [one_div_mul_one_div, ← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left hy' (by positivity)

end Hinf

end

/-! ## Phase -/
section




open Polynomial
open scoped ComplexConjugate
namespace Hinf

/-- Removing the direction of the monic polynomial makes the phase map injective. -/
theorem phase_injective {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    (P : ℂ[X]) (hP : P.natDegree ≤ 2*m)
    (hp : ∀ p ∈ phaseSites m, (P.eval p * conj ((designPoly a).eval p)).im = 0)
    (ht : (P.coeff (2*m)).re = 0) : P = 0 := by
  obtain ⟨c,hc⟩ := exact_phase (Z := phaseSites m) (design_degree a) (design_roots ha) hP
    (fun p h => phaseSites_unit p h) (by have h := phaseSites_card m; omega) hp
  have hc₁ : c.re = 0 := by
    rw [hc, coeff_C_mul, ← design_degree a, ← leadingCoeff,
      (design_monic a).leadingCoeff, mul_one] at ht
    exact ht
  obtain ⟨p, h⟩ := Finset.card_pos.mp (by have h := phaseSites_card m; omega : 0 < (phaseSites m).card)
  have hn : (designPoly a).eval p ≠ 0 := fun he =>
    (design_roots ha _ he).ne (phaseSites_unit _ h)
  have ht' := hp p h
  rw [hc,eval_mul,eval_C,mul_assoc,Complex.mul_conj,Complex.im_mul_ofReal] at ht'
  have hc₂ : c.im = 0 := (mul_eq_zero.mp ht').resolve_right (Complex.normSq_pos.mpr hn).ne'
  rw [hc, show c = 0 from Complex.ext hc₁ hc₂, map_zero, zero_mul]

/-- Quantitative phase estimate by integer row clearing. -/
theorem phase_coefficients {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {δ : ℝ} (hd : 0 ≤ δ) (P : ℂ[X]) (hP : P.natDegree ≤ 2*m)
    (hp : ∀ p ∈ phaseSites m, |(P.eval p * conj ((designPoly a).eval p)).im| ≤ δ)
    (ht : (P.coeff (2*m)).re = 0) :
    ∀ k, k ≤ 2*m → ‖P.coeff k‖ ≤ (scale a)^3 * δ := by
  have hy (p : ℂ) (h : p ∈ phaseSites m) :
      ‖conj ((designPoly a).eval p)‖ ≤ rowSize a := by
    rw [Complex.norm_conj,design_eval,norm_mul,norm_pow,phaseSites_unit _ h,one_pow,one_mul]
    exact (siteProduct_le_weight (fun i => (show 1 ≤ (a i : ℝ) by exact_mod_cast ha i))
      (phaseSites_unit p h)).trans (weight_row a ha)
  have hc (p : ℂ) (h : p ∈ phaseSites m) :
      ∃ D : ℝ, 1 ≤ D ∧ D ≤ rowSize a ∧ ∀ k : ℕ, k ≤ 2*m →
        ∃ x y : ℤ, (D:ℂ)*(p^k*conj ((designPoly a).eval p)) = (x:ℂ)+(y:ℂ)*Complex.I := by
    obtain ⟨D,h₁,h₂,h₃⟩ := site_clear a ha p h
    exact ⟨D,h₁,h₂,fun k hk => (h₃ k hk).2⟩
  intro k hk
  exact (sample_bound (n := 2*m) (Z := phaseSites m)
    (fun p => conj ((designPoly a).eval p)) true (rowSize_one_le a) hd
    (fun p h => phaseSites_unit _ h) hy hc
    (fun V hV hv ht' _ => phase_injective ha V hV hv (ht' rfl)) P hP hp
    (fun _ => by rw [ht,abs_zero]; exact hd) (by simp) k hk).trans
    (sample_factor a ha le_rfl hd)

theorem eval_coeff_bound {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n) {δ : ℝ}
    (hc : ∀ k, k ≤ n → ‖P.coeff k‖ ≤ δ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ ((n:ℝ)+1)*δ := by
  have he := congrArg (fun R : ℂ[X] => R.eval z) (polyOf_reconstruct hP)
  simp only [polyOf_eval] at he
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n+1), δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
        (hc i.val (Nat.le_of_lt_succ i.isLt))
    _ = _ := by simp

/-- Control the entire closed disk using the actual complex leading coefficient.
This is the normalization used in the monic root homotopy. -/
theorem phase_disk {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    (U : ℂ[X]) (hU : U.natDegree ≤ 2*m) {η : ℝ} (hη : 0 ≤ η)
    (hp : ∀ p ∈ phaseSites m,
      |(U.eval p * conj ((designPoly a).eval p)).im| ≤ (scale a)^2 * η) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖U.eval z - U.coeff (2*m) * (designPoly a).eval z‖ ≤ (scale a)^7 * η := by
  let T := designPoly a
  let c := U.coeff (2*m)
  let V := U - C (c.re:ℂ) * T
  let M := scale a
  obtain ⟨hM,hA,hn,_⟩ := scale_bounds a ha
  have hm : 100 ≤ M := hM
  have h0 : 0 < M := by linarith
  have ht : T.coeff (2*m) = 1 := by
    rw [← design_degree a, ← leadingCoeff]
    exact (design_monic a).leadingCoeff
  have hd : V.natDegree ≤ 2*m :=
    (natDegree_sub_le _ _).trans (max_le hU ((natDegree_C_mul_le _ _).trans (design_degree a).le))
  have top : V.coeff (2*m) = c - (c.re : ℂ) := by
    unfold V
    rw [coeff_sub,coeff_C_mul,ht,mul_one]
  have hv (p : ℂ) (h : p ∈ phaseSites m) :
      |(V.eval p * conj (T.eval p)).im| ≤ M^2*η := by
    unfold V
    rw [eval_sub,eval_mul,eval_C,sub_mul, mul_assoc,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact hp p h
  have hb := phase_coefficients ha (show 0 ≤ M^2*η by positivity) V hd hv
    (by rw [top,Complex.sub_re,Complex.ofReal_re,sub_self])
  have hdim : ((2*m:ℕ):ℝ)+1 ≤ M := by
    push_cast
    change ((16:ℝ)*m+25)^2 ≤ M at hn
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hw : weight (fun i => (a i : ℝ)) ≤ M := by
    have hw' : 1 ≤ weight (fun i => (a i : ℝ)) := by
      unfold weight
      simpa only [Finset.prod_const_one] using Finset.prod_le_prod (s := Finset.univ)
        (f := fun _ : Fin m => (1:ℝ)) (g := fun i => (a i:ℝ)+1)
        (fun _ _ => zero_le_one) (fun i _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact (le_self_pow₀ hw' (by decide : (4:ℕ) ≠ 0)).trans hA
  intro z hz
  have htz : ‖T.eval z‖ ≤ M := by
    change ‖(designPoly a).eval z‖ ≤ M
    rw [design_eval,norm_mul,norm_pow,norm_prod]
    apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz))
    apply le_trans _ hw
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i _
    have hai : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
    exact (norm_sub_le _ _).trans (by
      rw [Complex.norm_of_nonneg (shift_range hai).1]
      linarith [(shift_range hai).2])
  have h₁ : ‖V.eval z‖ ≤ M * (M^3 * (M^2 * η)) :=
    (eval_coeff_bound hd hb hz).trans (mul_le_mul_of_nonneg_right hdim (by positivity))
  have h₂ : ‖(c-(c.re:ℂ))*T.eval z‖ ≤ (M^3 * (M^2 * η))*M := by
    rw [norm_mul,← top]
    exact mul_le_mul (hb _ le_rfl) htz (norm_nonneg _) (by positivity)
  have he : U.eval z - c*T.eval z = V.eval z - (c-(c.re:ℂ))*T.eval z := by
    unfold V
    rw [eval_sub, eval_mul, eval_C]
    ring
  change ‖U.eval z - c*T.eval z‖ ≤ M^7 * η
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ M by linarith)
    (show 0 ≤ M^6*η by positivity)]

end Hinf

end

/-! ## Tests -/
section




open Polynomial
open scoped ComplexConjugate

namespace Hinf

/-- Uniform estimate for the imaginary part extracted from one approximate
segment condition. This step does not divide by a sampled denominator. -/
private theorem imag_test {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {M η : ℝ} (hM : 100 ≤ M) (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    {P Q : ℂ[X]} (hQ : Q.natDegree ≤ m)
    {p : ℂ} (hp : p ∈ phaseSites m) (hval : ‖Q.eval p‖ ≤ M)
    {v : ℂ} (hv : siteSet (fun i => (a i : ℝ)) p v)
    (he : ‖P.eval p - v*Q.eval p‖ ≤ η) :
    |((P * phaseStar m Q).eval p * conj ((designPoly a).eval p)).im| ≤ M^2 * η := by
  have hu := phaseSites_unit _ hp
  have hnot := not_or.mpr (phaseSites_nonreal _ hp)
  unfold siteSet at hv
  rw [if_neg hnot] at hv
  obtain ⟨t,_,_,hvt⟩ := hv
  let R : ℂ := ∏ i, (p - (shift (a i : ℝ) : ℂ))
  have hr : ‖R‖ ≤ M := by
    have h := (design_norms ha hM hA hu).2
    rw [design_eval,norm_mul,norm_pow,hu,one_pow,one_mul] at h
    exact h
  have hm : p^m * conj (p^m) = 1 := by rw [Complex.mul_conj',norm_pow,hu]; simp
  have hc : (P * phaseStar m Q).eval p * conj ((designPoly a).eval p) =
      (P.eval p - v * Q.eval p) * conj (Q.eval p * R) +
        (t:ℂ) * ((Q.eval p * R) * conj (Q.eval p * R)) := by
    rw [eval_mul, phaseStar_circle hQ hu, design_eval, map_mul]
    change _ * _ * (_ * conj R) = _
    rw [show v = (t:ℂ)*R from hvt, map_mul _ (Q.eval p)]
    calc
      _ = (p^m * conj (p^m)) * (P.eval p * conj (Q.eval p) * conj R) := by ring
      _ = _ := by rw [hm]; ring
  rw [hc,Complex.mul_conj,← Complex.ofReal_mul,Complex.add_im,Complex.ofReal_im,add_zero]
  apply le_trans (Complex.abs_im_le_norm _)
  rw [norm_mul,Complex.norm_conj,norm_mul,pow_two,mul_comm (M*M)]
  exact mul_le_mul he (mul_le_mul hval hr (norm_nonneg _) (by linarith))
    (by positivity) ((norm_nonneg _).trans he)

private theorem norm_phaseStar {m : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree ≤ m)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(phaseStar m Q).eval z‖ = ‖Q.eval z‖ := by
  rw [phaseStar_circle hQ hz,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_conj]

/-- Obtain a nonzero leading coefficient and small perturbation on the closed disk.
The two endpoint ratios use the same normalized denominator as the phase tests. -/
theorem tests_robust {m : ℕ} (hm : 1 ≤ m) {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    (h : FiniteTests a (tolerance a)) :
    ∃ (P J : ℂ[X]) (c : ℂ), c ≠ 0 ∧ (P * J).natDegree ≤ 2*m ∧
      (P * J).coeff (2*m) = c ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖(P * J).eval z - c * (designPoly a).eval z‖ < ‖c‖ * (1/(scale a)^6)^(2*m)) ∧
      ∀ s : ℂ, s = 1 ∨ s = -1 → 0 < ‖J.eval s‖ ∧
        |‖P.eval s‖ / ‖J.eval s‖ - 1| ≤ 1 / (scale a)^4 := by
  obtain ⟨f,g,hfg,htest⟩ := h
  let P := polyOf f
  let Q := polyOf g
  let U := P * phaseStar m Q
  let c := U.coeff (2*m)
  let M := scale a
  let η := tolerance a
  obtain ⟨hM,hA,hn,_⟩ := scale_bounds a ha
  have h100 : 100 ≤ M := hM
  have hpos : 0 < M := by linarith
  have hη : 0 < η := by change 0 < 1/M^(40*m); positivity
  have hd : (m+1:ℝ)^2 ≤ M := by
    change ((16:ℝ)*m+25)^2 ≤ M at hn
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hP : P.natDegree ≤ m := polyOf_degree f
  have hQ : Q.natDegree ≤ m := polyOf_degree g
  have hU : U.natDegree ≤ 2*m := by
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hP (phaseStar_degree hQ))
  have hf : ‖f‖ ≤ 1 := (norm_fst_le (f,g)).trans hfg.le
  have hg : ‖g‖ ≤ 1 := (norm_snd_le (f,g)).trans hfg.le
  have hphase (p : ℂ) (hp : p ∈ phaseSites m) :
      |(U.eval p * conj ((designPoly a).eval p)).im| ≤ M^2 * η := by
    obtain ⟨v,hv,he⟩ := htest p (phaseSites_sub m hp)
    exact imag_test ha h100 hA hQ hp ((polyOf_norm hg (phaseSites_unit p hp)).trans hd) hv he
  have herr : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖U.eval z - c * (designPoly a).eval z‖ ≤ M^7 * η :=
    phase_disk ha U hU hη.le hphase
  have hc : 1/M^13 ≤ ‖c‖ := by
    obtain ⟨p,hp,hpq⟩ := large_sample ha hfg
    have hu := phaseSites_unit p hp
    obtain ⟨v,hv,he⟩ := htest p (phaseSites_sub m hp)
    obtain ⟨hv₁,hv₂⟩ := segment_norms ha h100 hA hu hv
    have ht := (abs_norm_sub_norm_le (P.eval p) (v*Q.eval p)).trans he
    rw [norm_mul,abs_le] at ht
    have lower : 1/M^11 ≤ ‖U.eval p‖ := by
      change 1/M^11 ≤ ‖(P * phaseStar m Q).eval p‖
      rw [eval_mul,norm_mul,norm_phaseStar hQ hu]
      exact compare_models (η := η) h100 (norm_nonneg _) (norm_nonneg _) hv₁ hv₂
        (by linarith only [ht]) (by linarith only [ht])
        (gap_mono h100 (show 6 ≤ 40*m by omega)) hpq
    have hc' := (abs_norm_sub_norm_le _ _).trans (herr p hu.le)
    rw [norm_mul,abs_le] at hc'
    exact lead_lower (e := M^7 * η) h100 (norm_nonneg _) (design_norms ha h100 hA hu).2
      (by linarith only [lower,hc']) (gap_cost h100 (show 7+12 ≤ 40*m by omega))
  have hcpos := lt_of_lt_of_le (by positivity : 0 < 1/M^13) hc
  refine ⟨P, phaseStar m Q, c, norm_pos_iff.mp hcpos, hU, rfl, ?_, ?_⟩
  · intro z hz
    apply lt_of_le_of_lt (herr z hz)
    calc
      M^7 * η ≤ 1/M^(13+6*(2*m)+1) :=
        gap_cost h100 (show 7 + (13+6*(2*m)+1) ≤ 40*m by omega)
      _ < 1/M^(13+6*(2*m)) := by
        have hx : 0 < 1/M^(13+6*(2*m)+1) := by positivity
        linarith only [hx,gap_loss h100 (13+6*(2*m))]
      _ = 1/M^13 * (1/M^6)^(2*m) := by
        rw [pow_add,pow_mul,one_div_pow,one_div_mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · intro s hs
    have hu : ‖s‖ = 1 := by rcases hs with rfl|rfl <;> simp
    have hs' : s ∈ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ) :=
      Finset.mem_union_left _ (by rcases hs with rfl | rfl <;> simp [sampleSites])
    obtain ⟨v,hv,he⟩ := htest s hs'
    unfold siteSet at hv
    rw [if_pos hs] at hv
    have hnorm := (abs_norm_sub_norm_le (P.eval s) (v*Q.eval s)).trans he
    rw [norm_mul,hv,norm_pow,hu,one_pow,one_mul] at hnorm
    have hc' := (abs_norm_sub_norm_le _ _).trans (herr s hu.le)
    change |‖(P * phaseStar m Q).eval s‖ - ‖c * (designPoly a).eval s‖| ≤ M^7 * η at hc'
    rw [eval_mul,norm_mul,norm_phaseStar hQ hu,norm_mul,abs_le] at hc'
    rw [norm_phaseStar hQ hu]
    exact endpoint_numeric (e := M^7 * η) (η := η) h100 hc (design_norms ha h100 hA hu).1
      (gap_cost h100 (show 7+15 ≤ 40*m by omega)) (by linarith only [hc'])
      ((polyOf_norm hf hu).trans hd) (norm_nonneg _) hnorm
      (gap_mono h100 (show 20 ≤ 40*m by omega))

end Hinf

end

/-! ## Final -/
section




namespace Hinf

/-- The quantitative finite-site implication at the prescribed tolerance.
The proof counts nearby roots with multiplicities and uses separation
between distinct integer products. -/
theorem finite_gap {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    FiniteGap a (tolerance a) := by
  intro ht
  obtain ⟨P,J,c,hc,hd,htop,hclose,hend⟩ := tests_robust hm ha ht
  obtain ⟨hM,hA,hn,_⟩ := scale_bounds a ha
  obtain ⟨w, hw, hl, hr⟩ := match_design ha hM hA hc hd htop hclose
  exact ratio_split ha hM hA hn hc hw hl hr hend

/-- Unconditional correctness of the explicit polynomial-precision instance.
A yes instance has a rational, stable witness of exact degree m with a strict
margin. Any complex stable fit of degree at most m implies a yes instance. -/
theorem exact_reduction {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    precision a ≤ 1200 * (inputLength a)^4 ∧
    Target (16*m+24) (approximationTarget a (precision a)) ∧
    (ProductPartition a ↔ Fits m (approximationTarget a (precision a))) ∧
    (ProductPartition a ↔
      StrictFit m (dyadic (precision a)) (approximationTarget a (precision a))) :=
  ⟨precision_le a, polynomial_precision_equivalence hm a ha (finite_gap hm a ha)⟩

end Hinf

end

/-! ## Encoding -/
section

open Polynomial
open scoped ComplexConjugate
namespace Hinf
noncomputable section

/-- Explicit numerator and denominator before reducing the rational function. -/
def numerator {m : ℕ} (a : Fin m → ℕ) : ℂ[X] :=
  peakNum (dyadic (precision a))
    (mirror (roundedWeights (fun i => (a i : ℝ)) (precision a)))
    (mirror (centers (sampleSites m) (dyadic (precision a))))

def denominator {m : ℕ} (a : Fin m → ℕ) : ℂ[X] :=
  peakDen (dyadic (precision a)) (mirror (centers (sampleSites m) (dyadic (precision a))))

/-- All coefficients share the same positive integer denominator. -/
def CoeffEncoding (bits : ℕ) (P Q : ℂ[X]) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2^bits ∧
    ∀ R : ℂ[X], R = P ∨ R = Q → ∀ i, ∃ b : ℤ, |(b:ℝ)| ≤ 2^bits ∧
      R.coeff i = (b:ℂ) / (D:ℂ)

theorem encoding_dimensions {m : ℕ} (a : Fin m → ℕ) :
    40*(precision a + m + 2)*(16*m+24) + (2*(16*m+24)+2)
      ≤ 2000000*(inputLength a)^5 := by
  let L := inputLength a
  have h0 : 2 + m ≤ L := Nat.le_add_right _ _
  have hl : L ≤ L^4 := Nat.le_self_pow (by decide) _
  have h₁ : 40*(precision a + m + 2) ≤ 50000 * L^4 := by
    have hk : precision a ≤ 1200*L^4 := precision_le a
    omega
  have h₂ : 16*m+24 ≤ 16*L := by omega
  have h₃ : L ≤ L^5 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (50000 * L^4)*(16*L) + (2*(16*L)+2) := by gcongr
    _ = 800000*L^5 + (2*(16*L)+2) := by ring
    _ ≤ _ := by change _ ≤ 2000000*L^5; omega

private theorem two_weight {M e b : ℝ} {d u : ℂ} (hM : 100 ≤ M) (he : 0 < e)
    (hs : e*M^3 ≤ 1) (hb : |b| ≤ M) (hu : ‖u‖ = 1)
    (hd : ‖d - (height e b : ℂ)*u‖ ≤ (e^2)^2) : ‖d‖ ≤ 2 := by
  have hp : 0 < M := by linarith
  have hs' : e*M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : 1 ≤ M)
      (by decide : 3 ≠ (0 : ℕ))) he.le).trans hs
  have hw : e ≤ 1/10 := by nlinarith
  have heq : e ≤ 1 := by linarith
  have h₂ : e^2 * |b| ≤ e := by
    calc
      _ ≤ e^2*M := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = e*(e*M) := by ring
      _ ≤ e := mul_le_of_le_one_right he.le hs'
  have h₃ : e^3 ≤ e := by simpa using pow_le_pow_of_le_one he.le heq (show 1 ≤ (3:ℕ) by decide)
  have h₄ : (e^2)^2 ≤ e := by
    rw [← pow_mul]
    simpa using pow_le_pow_of_le_one he.le heq (show 1 ≤ (2*2:ℕ) by decide)
  have hh : |height e b| ≤ 1+e+e := by
    unfold height
    have ha : |e^2*b| ≤ e := by rw [abs_mul,abs_of_nonneg (sq_nonneg e)]; exact h₂
    rw [abs_le] at ha ⊢
    constructor <;> linarith [pow_pos he 3]
  have ht := norm_sub_le_norm_sub_add_norm_sub d ((height e b : ℂ)*u) 0
  rw [sub_zero,sub_zero,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs] at ht
  linarith only [ht,hd,h₄,hh,hw]

theorem construction_properties {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    let k := precision a
    let e := (dyadic k : ℝ)
    let w := mirror (centers (sampleSites m) e)
    let d := mirror (roundedWeights (fun j => (a j:ℝ)) k)
    0 < e ∧ e < 1 ∧ (∀ i, ‖w i‖ = 1) ∧ Function.Injective w ∧
    (∀ i, d i ≠ 0) ∧ (∀ i, ‖d i‖ ≤ 2) ∧
    Fintype.card ((↥(sampleSites m) × Fin 4) × Bool) = 16*m+24 := by
  let k := precision a
  let e := (dyadic k : ℝ)
  have ha' (i : Fin m) : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
  obtain ⟨hcard,hS,_,frame⟩ := canonical_frame ha'
  obtain ⟨hM,hA,hn,he⟩ := scale_bounds a ha
  obtain ⟨hs,_⟩ := precision_bounds hm hM he
  have hp : 0 < e := by unfold e k dyadic; positivity
  have h1 : 17*e*scale a ≤ 1 := by
    have h₂ : 100*scale a ≤ (scale a)^2 := by nlinarith
    have h₃ : 100*(scale a)^2 ≤ (scale a)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg (scale a))]
    change e * (scale a)^3 ≤ 1 at hs
    linarith only [hs, mul_le_mul_of_nonneg_left
      (by linarith : 17*scale a ≤ (scale a)^3) hp.le]
  have hw : e ≤ 1/16 := by nlinarith only [h1,hM,hp]
  have hsep : 17*e ≤ 1/scale a := (le_div_iff₀ (by linarith : 0 < scale a)).mpr h1
  obtain ⟨hw₁,hw₂,_⟩ := mirror_centers_at _ hS hp hw
    (fun x hx y hy hne => hsep.trans (sample_spacing m hn x hx y hy hne))
  have hr := weights_rounded (fun j => (a j:ℝ)) k
  have hd := mirror_round (u := sampleDir _) (b := sampleBound _) (ε := dyadic k)
    (fun i => (hr i).2.2)
  have hb := canonical_bounds ha' hM hA hn
  refine ⟨hp, by change e < 1; linarith, hw₁, ?_, ?_, ?_, ?_⟩
  · intro i j h
    by_contra hij
    have bad := hw₂ i j hij
    rw [h,sub_self,norm_zero] at bad
    exact not_lt_of_ge bad (pow_pos hp 5)
  · rintro ⟨i,_|_⟩
    · exact (hr i).2.1
    · exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hr i).2.1
  · intro i
    exact two_weight hM hp hs (hb.offsets i) (frame.unit i) (hd i)
  · simp [Fintype.card_prod, hcard]
    omega

theorem encoded_polynomials {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (numerator a).natDegree ≤ 16*m+24 ∧ (denominator a).natDegree = 16*m+24 ∧
    IsCoprime (numerator a) (denominator a) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → (denominator a).eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → (numerator a).eval z / (denominator a).eval z =
      approximationTarget a (precision a) z := by
  obtain ⟨he,h₁,hw,hi,hd,_,hn⟩ := construction_properties hm a ha
  obtain ⟨hP,hQ,hcop,hstable,heval⟩ := target_degree_spec _ _ he h₁ hw hi hd
  exact ⟨hP.trans hn.le,hQ.trans hn,hcop,hstable,heval⟩

end
end Hinf

end

/-! ## Den -/
section


open scoped ComplexConjugate
namespace Hinf

private theorem clear_nominal {m : ℕ} (p : ↥(sampleSites m)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^(2*(m+2)) ∧ GaussianInt ((n:ℂ)*p.val) := by
  have h := p.property
  simp only [sampleSites, Finset.mem_insert] at h
  rcases h with h | h | h
  · exact ⟨1,le_rfl,one_le_pow₀ (by decide : (1:ℕ) ≤ 2),by simpa [h] using GaussianInt.one⟩
  · refine ⟨1,le_rfl,one_le_pow₀ (by decide : (1:ℕ) ≤ 2),0-1,0,?_⟩
    simp [h]
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    refine ⟨1 + (i+1)^2, by omega, ?_, ?_⟩
    · have hi' := Finset.mem_range.mp hi
      have hmi : i+2 ≤ 2^(m+2) := by
        rw [pow_add]
        have hpow := Nat.lt_two_pow_self (n := m)
        omega
      rw [mul_comm 2 (m+2), pow_mul]
      exact le_trans (by nlinarith : 1+(i+1)^2 ≤ (i+2)^2) (Nat.pow_le_pow_left hmi 2)
    · rw [← he]
      simpa using clear_cayley (i+1)

private theorem clear_fraction (j r : ℕ) (hr : 0 < r) :
    GaussianInt ((((r^2+j^2:ℕ):ℂ)) * cayley ((j:ℝ)/r)) := by
  have he : (((r^2+j^2:ℕ):ℂ)) * cayley ((j:ℝ)/r) = ((r:ℂ)+(j:ℂ)*Complex.I)^2 := by
    rw [cayley, ← mul_div_assoc, div_eq_iff (cayley_den _)]
    push_cast
    have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  rw [he]
  exact ((GaussianInt.ofNat _).add ((GaussianInt.ofNat _).mul GaussianInt.I)).pow _

private theorem clear_rotation (k : ℕ) (j : Fin 4) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2^(10*k+5) ∧
      GaussianInt ((t:ℂ)*cayley (((j.val:ℝ)+1)*(dyadic k : ℝ)^5)) := by
  let r := 2^(5*k)
  have hr : 0 < r := by unfold r; positivity
  have hrs : 1 ≤ r^2 := one_le_pow₀ hr
  refine ⟨r^2+(j.val+1)^2, by omega, ?_, ?_⟩
  · have hjs : (j.val+1)^2 ≤ 16 := Nat.pow_le_pow_left j.isLt 2
    have h : 2^(10*k+5) = r^2 * 32 := by
      unfold r
      rw [pow_add, ← pow_mul, show 10*k = 5*k*2 by omega, show (2:ℕ)^5 = 32 by decide]
    rw [h]
    omega
  · have he : ((j.val:ℝ)+1)*(dyadic k : ℝ)^5 = ((j.val+1:ℕ):ℝ)/r := by
      unfold dyadic r
      push_cast
      rw [← pow_mul, div_pow, one_pow, mul_one_div, mul_comm k 5]
    rw [he]
    exact clear_fraction _ _ hr

private theorem clear_center {m : ℕ} (k : ℕ) (i : ↥(sampleSites m) × Fin 4) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2^(2*(m+2)+(10*k+5)) ∧
      GaussianInt ((c:ℂ)*centers (sampleSites m) (dyadic k) i) := by
  obtain ⟨n,hn,hn',hng⟩ := clear_nominal i.1
  obtain ⟨t,ht,ht',htg⟩ := clear_rotation k i.2
  refine ⟨n*t,one_le_mul_of_one_le_of_one_le hn ht,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul hn' ht'
  · rw [centers, Nat.cast_mul, mul_mul_mul_comm]
    exact hng.mul htg

private theorem clear_weight {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (i : ↥(sampleSites m) × Fin 4) :
    GaussianInt ((2:ℂ)^(4*k+2)*roundedWeights a k i) := by
  unfold roundedWeights
  obtain ⟨x,y,h⟩ := gridRound_grid k ((height (dyadic k) (sampleBound a i) : ℂ) * sampleDir a i)
  exact ⟨x,y,by rw [h,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]⟩

private theorem mirror_int {ι : Type} (x : ι → ℂ) (n : ℕ) (i : ι × Bool)
    (h : GaussianInt ((n:ℂ)*x i.1)) : GaussianInt ((n:ℂ)*mirror x i) := by
  rcases i with ⟨i,_|_⟩
  · exact h
  · simpa [mirror] using h.conj


private theorem clear_kernel_terms {k c : ℕ} {w d : ℂ}
    (hw : GaussianInt ((c:ℂ)*w)) (hd : GaussianInt ((2:ℂ)^(4*k+2)*d)) :
    let D := c * 2^(12*k) * 2^(4*k+2)
    let ε := (dyadic k : ℝ)
    GaussianInt ((D:ℂ) * ((ε^12:ℝ):ℂ) * d) ∧
    GaussianInt ((D:ℂ) * (1-((ε^12:ℝ):ℂ)) * conj w) := by
  dsimp only
  have hdye : (((dyadic k : ℝ)^12 : ℝ):ℂ) = 1 / (2:ℂ)^(12*k) := by
    unfold dyadic
    push_cast
    rw [← pow_mul, div_pow, one_pow, mul_comm k 12]
  rw [hdye]
  push_cast
  have h2 : GaussianInt (2:ℂ) := by simpa using GaussianInt.ofNat 2
  have hcancel : (2:ℂ)^(12*k)*(1/2^(12*k)) = 1 :=
    mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))
  have hsub : (2:ℂ)^(12*k)*(1-1/2^(12*k)) = (2:ℂ)^(12*k)-1 := by
    rw [mul_sub, mul_one, hcancel]
  constructor
  · convert (GaussianInt.ofNat c).mul hd using 1
    calc
      _ = ((2:ℂ)^(12*k)*(1/2^(12*k))) * ((c:ℂ)*(2^(4*k+2)*d)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  · have hc : GaussianInt ((c:ℂ)*conj w) := by simpa using hw.conj
    convert (hc.mul ((h2.pow (12*k)).sub GaussianInt.one)).mul (h2.pow (4*k+2)) using 1
    rw [← hsub]
    ring

/-- Positive integer denominators for the two coefficients of each kernel.
Each bound is linear in k and m after taking binary logarithms. -/
theorem clear_terms {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    let ε := (dyadic k : ℝ)
    let w := mirror (centers (sampleSites m) ε)
    let d := mirror (roundedWeights a k)
    ∃ D : ((↥(sampleSites m) × Fin 4) × Bool) → ℕ,
      (∀ i, 1 ≤ D i ∧ D i ≤ 2^(40*(k+m+2))) ∧
      (∀ i, GaussianInt ((D i : ℂ) * ((ε^12:ℝ):ℂ) * d i)) ∧
      (∀ i, GaussianInt ((D i : ℂ) * (1-((ε^12:ℝ):ℂ)) * conj (w i))) := by
  dsimp only
  choose c hc hc' hcw using clear_center (m := m) k
  have hweight (i : (↥(sampleSites m) × Fin 4) × Bool) :
      GaussianInt ((2:ℂ)^(4*k+2)*mirror (roundedWeights a k) i) := by
    have h : GaussianInt (((2^(4*k+2):ℕ):ℂ) * roundedWeights a k i.1) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using clear_weight a k i.1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      mirror_int (roundedWeights a k) (2^(4*k+2)) i h
  have both (i : (↥(sampleSites m) × Fin 4) × Bool) :=
    clear_kernel_terms (k := k)
      (mirror_int (centers (sampleSites m) (dyadic k)) (c i.1) i (hcw i.1))
      (hweight i)
  refine ⟨fun i => c i.1 * 2^(12*k) * 2^(4*k+2),?_,fun i => (both i).1,fun i => (both i).2⟩
  intro i
  constructor
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hc i.1) (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)))
      (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hc' i.1)))
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)

end Hinf

end

/-! ## Product -/
section

open Polynomial
open scoped ComplexConjugate

namespace Hinf

private theorem giZero : GaussianInt 0 := ⟨0,0,by simp⟩

/-- Clearing a linear product with one denominator per factor. The estimate
applies to every partial product as well as to the final denominator. -/
theorem linear_product_coeffs {ι : Type} (c : ι → ℂ) (D : ι → ℕ)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hD : ∀ i, GaussianInt ((D i : ℂ) * c i)) (s : Finset ι) :
    ∀ k, GaussianInt ((∏ i ∈ s, (D i : ℂ)) * (∏ i ∈ s, (1 - C (c i) * X)).coeff k) ∧
      ‖(∏ i ∈ s, (1 - C (c i) * X)).coeff k‖ ≤ (2:ℝ)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, coeff_one]
    split
    · exact ⟨GaussianInt.one, norm_one.le⟩
    · exact ⟨giZero, by simp⟩
  | @insert i s his ih =>
    intro k
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.card_insert_of_notMem his,
      pow_succ, sub_mul, one_mul, mul_assoc (C (c i)), coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, mul_zero, sub_zero, mul_assoc]
      exact ⟨(GaussianInt.ofNat _).mul (ih 0).1, (ih 0).2.trans
        (le_mul_of_one_le_right (by positivity) (by norm_num))⟩
    | succ k =>
      rw [coeff_X_mul]
      constructor
      · rw [mul_sub, mul_assoc, mul_mul_mul_comm (D i : ℂ)]
        exact ((GaussianInt.ofNat _).mul (ih (k+1)).1).sub ((hD i).mul (ih k).1)
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, mul_two]
        exact add_le_add (ih (k+1)).2 ((mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (ih k).2)


/-- Every coefficient has a common denominator given by the product of
the individual denominators. The unscaled magnitudes grow at most exponentially
in the number of factors, hence their logarithms grow at most linearly. -/
theorem peak_coeffs_bound {ι : Type} [Fintype ι] (w d : ι → ℂ) (D : ι → ℕ)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hw : ∀ i, ‖w i‖ = 1) (hd : ∀ i, ‖d i‖ ≤ 2)
    (hnum : ∀ i, GaussianInt ((D i : ℂ) * ((ε^12:ℝ):ℂ) * d i))
    (hden : ∀ i, GaussianInt ((D i : ℂ) * (1-((ε^12:ℝ):ℂ)) * conj (w i))) :
    (∀ k, GaussianInt ((∏ i, (D i : ℂ)) * (peakNum ε d w).coeff k) ∧
      ‖(peakNum ε d w).coeff k‖ ≤ (2:ℝ)^(2*Fintype.card ι+2)) ∧
    (∀ k, GaussianInt ((∏ i, (D i : ℂ)) * (peakDen ε w).coeff k) ∧
      ‖(peakDen ε w).coeff k‖ ≤ (2:ℝ)^(2*Fintype.card ι+2)) := by
  classical
  let c : ι → ℂ := fun i => (1-((ε^12:ℝ):ℂ))*conj (w i)
  have hε := pow_le_one₀ he.le he1 (n := 12)
  have hc (i : ι) : ‖c i‖ ≤ 1 := by
    rw [show c i = (1-((ε^12:ℝ):ℂ))*conj (w i) from rfl, norm_mul, Complex.norm_conj,
      hw, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, 
      Complex.norm_of_nonneg (sub_nonneg.mpr hε)]
    exact sub_le_self _ (by positivity)
  have hc' (i : ι) : GaussianInt ((D i : ℂ) * c i) := by
    rw [show c i = (1-((ε^12:ℝ):ℂ))*conj (w i) from rfl, ← mul_assoc]
    exact hden i
  have hprod (s : Finset ι) (k : ℕ) :
      GaussianInt ((∏ i ∈ s, (D i : ℂ)) * (∏ i ∈ s, peakLinear ε (w i)).coeff k) ∧
      ‖(∏ i ∈ s, peakLinear ε (w i)).coeff k‖ ≤ (2:ℝ)^s.card :=
    linear_product_coeffs c D hc hc' s k
  constructor
  · intro k
    rw [peakNum, finset_sum_coeff]
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_induction _ GaussianInt (fun _ _ => GaussianInt.add) giZero ?_
      intro i hi
      rw [coeff_C_mul, ← Finset.mul_prod_erase _ (fun i => (D i:ℂ)) hi,
        mul_mul_mul_comm, mul_comm (d i), ← mul_assoc (D i:ℂ)]
      exact (hnum i).mul (hprod (Finset.univ.erase i) k).1
    · let N := Fintype.card ι
      refine (norm_sum_le _ _).trans (le_trans (b := ∑ _i : ι, 2 * (2:ℝ)^N) ?_ ?_)
      · apply Finset.sum_le_sum
        intro i _
        rw [coeff_C_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (pow_nonneg he.le _)]
        refine mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hε).trans (hd i)) ?_
          (norm_nonneg _) (by norm_num)
        exact (hprod (Finset.univ.erase i) k).2.trans
          (pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _))
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hN : (N:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        calc
          _ ≤ (2:ℝ)^N * (2 * (2:ℝ)^N) := mul_le_mul_of_nonneg_right hN (by positivity)
          _ = (2:ℝ)^(2*N+1) := by rw [pow_succ, two_mul N, pow_add]; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold N; omega)
  · intro k
    obtain ⟨h₁,h₂⟩ := hprod Finset.univ k
    rw [Finset.card_univ] at h₂
    exact ⟨h₁,h₂.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩


/-- The rational bit bound follows from the complex coefficient estimate
once reflection has made both polynomial coefficients real. -/
theorem real_fraction {D : ℕ} {z : ℂ} (hd : 0 < D) (hr : conj z = z)
    (hi : GaussianInt ((D : ℂ)*z)) :
    ∃ b : ℤ, z = (b:ℂ) / (D:ℂ) ∧ |(b:ℝ)| = (D:ℝ)*‖z‖ := by
  obtain ⟨b,c,h⟩ := hi
  have hDz : (D:ℂ) * z = (b:ℂ) := by
    apply Complex.ext
    · rw [h]
      simp
    · apply (Complex.conj_eq_iff_im.mp (show conj ((D:ℂ)*z) = (D:ℂ)*z by simp [hr])).trans
      simp
  refine ⟨b, (eq_div_iff (by exact_mod_cast hd.ne' : (D:ℂ) ≠ 0)).mpr
    ((mul_comm _ _).trans hDz), ?_⟩
  have he : ‖(D:ℂ) * z‖ = ‖(b:ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) hDz
  rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at he
  exact he.symm

end Hinf

end

/-! ## Output -/
section



open Polynomial
open scoped ComplexConjugate

namespace Hinf

/-- Bit bounds for common-denominator expansion of two real polynomials. -/
private theorem fraction_cost {ι : Type} [Fintype ι] {B : ℕ} (D : ι → ℕ)
    (hd : ∀ i, 1 ≤ D i ∧ D i ≤ 2^B)
    {P Q : ℂ[X]} (hp : ∀ k, conj (P.coeff k) = P.coeff k)
    (hq : ∀ k, conj (Q.coeff k) = Q.coeff k)
    (hpc : ∀ k, GaussianInt ((∏ i, (D i : ℂ)) * P.coeff k) ∧
      ‖P.coeff k‖ ≤ (2:ℝ)^(2*Fintype.card ι+2))
    (hqc : ∀ k, GaussianInt ((∏ i, (D i : ℂ)) * Q.coeff k) ∧
      ‖Q.coeff k‖ ≤ (2:ℝ)^(2*Fintype.card ι+2)) {bits : ℕ}
    (hbits : B*Fintype.card ι + (2*Fintype.card ι+2) ≤ bits) :
    CoeffEncoding bits P Q := by
  let d := ∏ i, D i
  have h₁ : 0 < d := Finset.prod_pos fun i _ => (hd i).1
  have h₂ : d ≤ 2^(B*Fintype.card ι) := by
    calc
      _ ≤ ∏ _i : ι, 2^B := Finset.prod_le_prod' (fun i _ => (hd i).2)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,pow_mul]
  refine ⟨d,h₁,h₂.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  intro R hR i
  have hs : conj (R.coeff i) = R.coeff i ∧
      GaussianInt ((∏ j, (D j : ℂ))*R.coeff i) ∧
      ‖R.coeff i‖ ≤ (2:ℝ)^(2*Fintype.card ι+2) := by
    rcases hR with rfl|rfl
    · exact ⟨hp i,hpc i⟩
    · exact ⟨hq i,hqc i⟩
  have hgi : GaussianInt ((d:ℂ)*R.coeff i) := by
    unfold d
    rw [Nat.cast_prod]
    exact hs.2.1
  obtain ⟨b, hb, hb'⟩ := real_fraction h₁ hs.1 hgi
  refine ⟨b,?_,hb⟩
  rw [hb']
  calc
    _ ≤ (2:ℝ)^(B*Fintype.card ι)*2^(2*Fintype.card ι+2) :=
      mul_le_mul (by exact_mod_cast h₂) hs.2.2 (norm_nonneg _) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hbits

/-- No choice of a different target is needed. The actual two polynomials of
the construction have a common integer denominator and polynomial bit widths. -/
theorem output_bits {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    CoeffEncoding (2000000*(inputLength a)^5) (numerator a) (denominator a) := by
  let k := precision a
  let e := (dyadic k : ℝ)
  let w := centers (sampleSites m) e
  let d := roundedWeights (fun j => (a j:ℝ)) k
  obtain ⟨he,h₁,hw,_,_,hd,hc⟩ := construction_properties hm a ha
  obtain ⟨D,hD,hnum,hden⟩ := clear_terms (fun j => (a j:ℝ)) k
  obtain ⟨hp,hq⟩ := peak_coeffs_bound (mirror w) (mirror d) D he h₁.le hw hd hnum hden
  obtain ⟨hpr,hqr⟩ := mirror_poly w d e
  apply fraction_cost D hD hpr hqr hp hq
  rw [hc]
  exact encoding_dimensions a

end Hinf

end

/-! ## Optimum -/
section


open Polynomial
namespace Hinf

/-- Uniform error bounds on the unit circle for stable complex rational models.
For exact degree the pair must be reduced. In the degree-at-most problem
a common factor is harmless because the denominator is zero-free on the disk. -/
def feasibleBounds (m : ℕ) (exactDegree : Bool) (G : ℂ → ℂ) : Set ℝ :=
  { r | 0 ≤ r ∧ ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    (exactDegree = true → IsCoprime P Q ∧ max P.natDegree Q.natDegree = m) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ r }

/-- The infimum of feasible uniform error bounds. This definition does not
require an optimizing model to exist. -/
noncomputable def optimum (m : ℕ) (exactDegree : Bool) (G : ℂ → ℂ) : ℝ :=
  sInf (feasibleBounds m exactDegree G)

theorem feasible_bddBelow (m : ℕ) (e : Bool) (G : ℂ → ℂ) :
    BddBelow (feasibleBounds m e G) :=
  ⟨0, fun _ hr => hr.1⟩

theorem Target.bounded_on_circle {N : ℕ} {G : ℂ → ℂ} (hG : Target N G) :
    ∃ R : ℝ, ∀ z : ℂ, ‖z‖ = 1 → ‖G z‖ ≤ R := by
  obtain ⟨A,B,_,_,_,_,_,hB,he⟩ := hG
  have hc : ContinuousOn (fun z => A.eval z / B.eval z) (Metric.sphere (0 : ℂ) 1) := by
    refine A.continuousOn.div B.continuousOn ?_
    intro z hz
    exact hB z (le_of_eq (by simpa [Metric.mem_sphere] using hz))
  obtain ⟨R,hR⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image hc.norm
  refine ⟨R,fun z hz => ?_⟩
  rw [← he z hz.le]
  exact hR ⟨z,by simpa [Metric.mem_sphere] using hz,rfl⟩

/-- The monomial z^m works at a sufficiently large bound, including for m = 0. -/
theorem feasible_nonempty {N : ℕ} {G : ℂ → ℂ} (m : ℕ) (e : Bool) (hG : Target N G) :
    (feasibleBounds m e G).Nonempty := by
  obtain ⟨R,hR⟩ := hG.bounded_on_circle
  have hr : 0 ≤ R := (norm_nonneg _).trans (hR 1 norm_one)
  refine ⟨R+1,by positivity,X^m,1,by simp,by simp,?_,by simp,?_⟩
  · exact fun _ => ⟨isCoprime_one_right,by simp⟩
  · intro z hz
    rw [eval_pow,eval_X,eval_one,div_one]
    exact (norm_sub_le _ _).trans (add_le_add (hR z hz) (by rw [norm_pow,hz,one_pow]))

theorem optimum_le_of_strict {m : ℕ} {G : ℂ → ℂ} {ε : ℝ}
    (e : Bool) (h : StrictFit m ε G) : optimum m e G ≤ 1 - ε^3/2 := by
  obtain ⟨P,Q,_,_,hP,hQ,hcop,hn,hfit⟩ := h
  apply csInf_le (feasible_bddBelow m e G)
  refine ⟨(norm_nonneg _).trans (hfit 1 norm_one),P,Q,hP.le,hQ,?_,hn,hfit⟩
  exact fun _ => ⟨hcop,by rw [hP,max_eq_left hQ]⟩

theorem optimum_ge_of_no_fit {m N : ℕ} {G : ℂ → ℂ}
    (e : Bool) (hG : Target N G) (hn : ¬ Fits m G) : 1 ≤ optimum m e G := by
  apply le_csInf (feasible_nonempty m e hG)
  rintro r ⟨_,P,Q,hP,hQ,_,hst,hfit⟩
  by_contra! hr
  exact hn ⟨P,Q,hP,hQ,hst,fun z hz => (hfit z hz).trans hr.le⟩

end Hinf

end

/-! ## Theorem -/
section



open Polynomial
namespace Hinf
noncomputable section

/-- The quotient of the two polynomials that are output by the reduction. -/
def instanceFunction {m : ℕ} (a : Fin m → ℕ) (z : ℂ) :=
  (numerator a).eval z / (denominator a).eval z

/-- End-to-end mathematical statement. The Boolean flag controls whether the
approximant must be reduced of exact degree m (true) or may have degree ≤ m
(false). Both objectives have the same separated yes and no cases. -/
theorem full_reduction {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    let k := precision a
    let ε := (dyadic k : ℝ)
    let G := instanceFunction a
    k ≤ 1200 * (inputLength a)^4 ∧ 0 < ε ∧
    CoeffEncoding (2000000*(inputLength a)^5) (numerator a) (denominator a) ∧
    (numerator a).natDegree ≤ 16*m+24 ∧ (denominator a).natDegree = 16*m+24 ∧
    IsCoprime (numerator a) (denominator a) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → (denominator a).eval z ≠ 0) ∧
    Target (16*m+24) G ∧
    (ProductPartition a ↔ Fits m G) ∧
    (ProductPartition a ↔ StrictFit m ε G) ∧
    ∀ exactDegree : Bool,
      (ProductPartition a → optimum m exactDegree G ≤ 1 - ε^3/2) ∧
      (¬ProductPartition a → 1 ≤ optimum m exactDegree G) ∧
      (ProductPartition a ↔ optimum m exactDegree G < 1) := by
  dsimp only
  let G := instanceFunction a
  let ε := (dyadic (precision a) : ℝ)
  have hε : 0 < ε := by unfold ε dyadic; positivity
  obtain ⟨hk,hT,he,hs⟩ := exact_reduction hm a ha
  obtain ⟨hp,hq,hcop,hst,heval⟩ := encoded_polynomials hm a ha
  have ht : Target (16*m+24) G := by
    obtain ⟨P,Q,hP,hQ,h₁,h₂,h₃,h₄,h₅⟩ := hT
    exact ⟨P,Q,hP,hQ,h₁,h₂,h₃,h₄,fun z hz => (h₅ z hz).trans (heval z hz).symm⟩
  have hf : Fits m G → ProductPartition a := by
    rintro ⟨P,Q,hP,hQ,hden,hfit⟩
    apply he.mpr
    refine ⟨P,Q,hP,hQ,hden,fun z hz => ?_⟩
    rw [← heval z hz.le]
    exact hfit z hz
  have hstrict : ProductPartition a → StrictFit m ε G := by
    intro hy
    obtain ⟨P,Q,hP,hQ,h₁,h₂,h₃,h₄,h₅⟩ := hs.mp hy
    refine ⟨P,Q,hP,hQ,h₁,h₂,h₃,h₄,fun z hz => ?_⟩
    change ‖(numerator a).eval z / (denominator a).eval z - _‖ ≤ _
    rw [heval z hz.le]
    exact h₅ z hz
  refine ⟨hk,hε,output_bits hm a ha,hp,hq,hcop,hst,ht,
    ⟨fun hp' => strict_fits hε (hstrict hp'),hf⟩,
    ⟨hstrict, fun hs' => hf (strict_fits hε hs')⟩,?_⟩
  intro e
  have hyes : ProductPartition a → optimum m e G ≤ 1 - ε^3/2 :=
    fun hy => optimum_le_of_strict e (hstrict hy)
  have hno : ¬ProductPartition a → 1 ≤ optimum m e G :=
    fun hn => optimum_ge_of_no_fit e ht (fun h => hn (hf h))
  exact ⟨hyes,hno,⟨fun hy => (hyes hy).trans_lt (sub_lt_self _ (by positivity)),
    fun hl => Classical.byContradiction (fun hn => (not_lt_of_ge (hno hn)) hl)⟩⟩

/-- The error in an approximate value may be as large as ε³/8. Testing
the result at 1 − ε³/4 still decides Product Partition. -/
theorem read_approximate_value {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ)
    (ha : ∀ i, 1 ≤ a i) (e : Bool) (v : ℝ)
    (hv : |v - optimum m e (instanceFunction a)| ≤ (dyadic (precision a) : ℝ)^3/8) :
    ProductPartition a ↔ v < 1 - (dyadic (precision a) : ℝ)^3/4 := by
  obtain ⟨_,hε,_,_,_,_,_,_,_,_,hg⟩ := full_reduction hm a ha
  obtain ⟨hy,hn,_⟩ := hg e
  rw [abs_le] at hv
  constructor
  · intro h
    linarith only [hv,hy h,pow_pos hε 3]
  · intro h
    by_contra hh
    linarith only [hv,h,hn hh,pow_pos hε 3]

/-- At equal input and output degrees, copying the target gives error zero. -/
theorem equal_degree {n : ℕ} {G : ℂ → ℂ} (hG : Target n G) :
    ∃ P Q : ℂ[X], RatCoeffs P ∧ RatCoeffs Q ∧ P.natDegree ≤ n ∧ Q.natDegree = n ∧
      IsCoprime P Q ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ = 0 := by
  obtain ⟨P,Q,hP,hQ,h₁,h₂,h₃,h₄,h₅⟩ := hG
  refine ⟨P,Q,hP,hQ,h₁,h₂,h₃,h₄,fun z hz => ?_⟩
  rw [h₅ z hz.le,sub_self,norm_zero]

end
end Hinf

end
