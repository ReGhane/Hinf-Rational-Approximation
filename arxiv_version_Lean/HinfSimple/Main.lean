import HinfSimple.Instance
import HinfSimple.Split

/-!
# The main theorem

* `verified_reduction` is Theorem 2 of the paper without the statement about running time. It also
  bounds the size of the output.
* `strictFit_of_split` and `split_of_fits` are the two directions. They hold for every choice of
  the primes and for every rounding within `ε^20`.
* `read_approximate_value` and `read_binary_places` are Corollary 14.

The definitions `ProductPartition`, `RatCoeffs`, `Target`, `Fits`, `feasibleBounds` and `optimum`
are the same as in the formalization of the first construction (`Hinf.verified_reduction`).
`optimumVersion` extends `optimum` to real coefficients.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

/-! ## The approximation problem -/

/-- A rational input in reduced form, identified with its function on the disk. -/
def Target (N : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ A B : ℂ[X], RatCoeffs A ∧ RatCoeffs B ∧
    A.natDegree ≤ N ∧ B.natDegree = N ∧ IsCoprime A B ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z / B.eval z = G z

/-- A complex, stable model of degree at most m meets the unit threshold.
Requiring a pole-free representation allows cancellation before this test. -/
def Fits (m : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ 1

/-- The same without stability: the model may have poles anywhere off the unit circle. -/
def FitsUnstable (m : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    (∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ 1

/-- A reduced model with rational coefficients, exact degree m and error at most r. -/
def StrictFit (m : ℕ) (r : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], RatCoeffs P ∧ RatCoeffs Q ∧ P.natDegree = m ∧ Q.natDegree ≤ m ∧
    IsCoprime P Q ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ r

/-- The four versions of the problem: the degree may be required to be exactly m, and the
coefficients may be required to be real. -/
def FitsVersion (m : ℕ) (exactDegree realCoeffs : Bool) (G : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    (exactDegree = true → IsCoprime P Q ∧ max P.natDegree Q.natDegree = m) ∧
    (realCoeffs = true → ∀ k, (P.coeff k).im = 0 ∧ (Q.coeff k).im = 0) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ 1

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

/-- The uniform error bounds for each of the four versions of the problem. -/
def boundsVersion (m : ℕ) (exactDegree realCoeffs : Bool) (G : ℂ → ℂ) : Set ℝ :=
  { r | 0 ≤ r ∧ ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    (exactDegree = true → IsCoprime P Q ∧ max P.natDegree Q.natDegree = m) ∧
    (realCoeffs = true → ∀ k, (P.coeff k).im = 0 ∧ (Q.coeff k).im = 0) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ r }

/-- The optimal error for each of the four versions of the problem. -/
noncomputable def optimumVersion (m : ℕ) (exactDegree realCoeffs : Bool) (G : ℂ → ℂ) : ℝ :=
  sInf (boundsVersion m exactDegree realCoeffs G)

/-- For complex coefficients `optimumVersion` is `optimum`. -/
theorem optimumVersion_false (m : ℕ) (e : Bool) (G : ℂ → ℂ) :
    optimumVersion m e false G = optimum m e G := by
  simp [optimumVersion, optimum, boundsVersion, feasibleBounds]

theorem RatCoeffs.im_eq_zero {P : ℂ[X]} (h : RatCoeffs P) (k : ℕ) : (P.coeff k).im = 0 := by
  obtain ⟨x, hx⟩ := h k
  rw [hx, ← Complex.ofReal_ratCast]
  exact Complex.ofReal_im _

theorem StrictFit.version {m : ℕ} {r : ℝ} {G : ℂ → ℂ} (hr : r ≤ 1) (h : StrictFit m r G)
    (e c : Bool) : FitsVersion m e c G := by
  obtain ⟨P, Q, hPr, hQr, hP, hQ, hcop, hst, hfit⟩ := h
  exact ⟨P, Q, hP.le, hQ, fun _ => ⟨hcop, by rw [hP, max_eq_left hQ]⟩,
    fun _ k => ⟨hPr.im_eq_zero k, hQr.im_eq_zero k⟩, hst, fun z hz => (hfit z hz).trans hr⟩

theorem FitsVersion.fits {m : ℕ} {G : ℂ → ℂ} {e c : Bool} (h : FitsVersion m e c G) :
    Fits m G := by
  obtain ⟨P, Q, hP, hQ, _, _, hst, hfit⟩ := h
  exact ⟨P, Q, hP, hQ, hst, hfit⟩

theorem Fits.unstable {m : ℕ} {G : ℂ → ℂ} (h : Fits m G) : FitsUnstable m G := by
  obtain ⟨P, Q, hP, hQ, hst, hfit⟩ := h
  exact ⟨P, Q, hP, hQ, fun z hz => hst z hz.le, hfit⟩

/-! ## Both directions, for any rounding -/

section Equivalence
variable {m : ℕ} (hm : 1 ≤ m) {a p : Fin m → ℕ} (ha : ∀ i, 2 ≤ a i) (hp : GoodPrimes a p)
  {cc dd : Grid m → ℂ} (hCD : Approx m (bb a p) cc dd) {G : ℂ → ℂ}
  (hG : ∀ z : ℂ, ‖z‖ = 1 → G z = GG (eps m (bb a p)) cc dd z)
include hm ha hp hCD hG

/-- Step 3 of the proof: a split gives a good approximation. -/
theorem strictFit_of_split (hs : ProductPartition a) :
    StrictFit m (1 - eps m (bb a p) ^ 3 / (2 * BB (bb a p))) G := by
  have h := bb_adm hp hm ha
  obtain ⟨J, hJ, hJs⟩ := (split_iff hp).mp hs
  obtain ⟨P, Q, hPr, hQr, hP, hQ, hcop, hst, hev⟩ := model h hJ
  refine ⟨P, Q, hPr, hQr, hP, hQ, hcop, hst, fun z hz => ?_⟩
  rw [hev z hz.le, hG z hz]
  exact forward h hJ hJs hCD hz

/-- Step 4 of the proof: a good approximation gives a split. Stability is not needed. -/
theorem split_of_fits (hf : FitsUnstable m G) : ProductPartition a := by
  obtain ⟨P, Q, hP, hQ, hst, hfit⟩ := hf
  refine (split_iff hp).mpr (reverse (bb_adm hp hm ha) hCD hP hQ hst fun z hz => ?_)
  rw [← hG z hz]
  exact hfit z hz

end Equivalence

/-! ## The reduction -/

section Reduction
variable {m : ℕ}

/-- The integers `b_k` for the input `a`, with the first primes that divide none of the `a_j`. -/
noncomputable def ints (a : Fin m → ℕ) : Fin m ⊕ Fin m → ℕ := bb a (prim a)

/-- The numerator of `G`, a polynomial with integer coefficients. -/
noncomputable def numerator (a : Fin m → ℕ) : ℤ[X] := numI m (ints a)

/-- The denominator of `G`, a polynomial with integer coefficients. -/
noncomputable def denominator (a : Fin m → ℕ) : ℤ[X] := denI m (ints a)

/-- The function `G` for the input `a`. -/
noncomputable def target (a : Fin m → ℕ) (z : ℂ) : ℂ :=
  evalC (numerator a) z / evalC (denominator a) z

/-- `ε³ / (2B)`, the margin in the yes case. -/
noncomputable def margin (a : Fin m → ℕ) : ℝ := eps m (ints a) ^ 3 / (2 * BB (ints a))

variable (hm : 1 ≤ m) {a : Fin m → ℕ} (ha : ∀ i, 2 ≤ a i)
include hm ha

theorem ints_adm : Adm m (ints a) := bb_adm (prim_good ha) hm ha

theorem target_eq {z : ℂ} (hz : ‖z‖ = 1) :
    target a z = GG (eps m (ints a)) (cen m (ints a)) (wei m (ints a)) z :=
  inst_eq (ints_adm hm ha) hz.le

theorem margin_pos : 0 < margin a := by
  have h := ints_adm hm ha
  have h₁ := h.eps_pos
  have h₂ : (0 : ℝ) < BB (ints a) := by exact_mod_cast h.B_pos
  unfold margin
  positivity

/-! ### Size -/

theorem inputLength_ge : m + 3 ≤ inputLength a := by
  have h₁ : 1 ≤ ∑ i, (a i).size := by
    have i : Fin m := ⟨0, hm⟩
    have h2 : 1 ≤ (a i).size := Nat.size_pos.mpr (by have := ha i; omega)
    exact h2.trans (single_le_sum (f := fun i => (a i).size) (fun _ _ => Nat.zero_le _) (mem_univ i))
  unfold inputLength
  omega

omit hm ha in
theorem four_sq_le {n : ℕ} (hn : 5 ≤ n) : 4 * n ^ 2 ≤ 2 ^ (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc 4 * (n + 1) ^ 2 ≤ 2 * (4 * n ^ 2) := by nlinarith
      _ ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1 + 2) := by ring

theorem inputLength_ge' : 5 ≤ inputLength a := by
  have h₁ : 2 ≤ ∑ i, (a i).size := by
    have i : Fin m := ⟨0, hm⟩
    have h2 : 2 ≤ (a i).size := by
      have h3 : 1 < (a i).size := Nat.lt_size.mpr (by have := ha i; omega)
      exact h3
    exact h2.trans (single_le_sum (f := fun i => (a i).size) (fun _ _ => Nat.zero_le _) (mem_univ i))
  unfold inputLength
  omega

theorem BB_le : BB (ints a) ≤ 2 ^ (2 * inputLength a ^ 2) := by
  have hL5 := inputLength_ge' hm ha
  set L := inputLength a with hL
  set S := ∑ i, (a i).size with hS
  have h₁ : ∏ i, prim a i ≤ 2 ^ ((L + 2) * m) := by
    calc ∏ i, prim a i ≤ ∏ _i : Fin m, 2 ^ (L + 2) :=
          prod_le_prod' fun i _ => (prim_le ha i).trans (four_sq_le hL5)
      _ = 2 ^ ((L + 2) * m) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have h₂ : ∏ i, a i ≤ 2 ^ S := by
    rw [hS, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => (Nat.lt_size_self (a i)).le
  unfold BB ints
  rw [Fintype.prod_sum_type]
  calc (∏ i, bb a (prim a) (.inl i)) * ∏ i, bb a (prim a) (.inr i)
      = (∏ i, prim a i) * ((∏ i, a i) * ∏ i, prim a i) := by
        have h3 : ∏ i, bb a (prim a) (.inr i) = (∏ i, a i) * ∏ i, prim a i := by
          change ∏ i, a i * prim a i = _
          rw [prod_mul_distrib]
        rw [h3]; rfl
    _ ≤ 2 ^ ((L + 2) * m) * (2 ^ S * 2 ^ ((L + 2) * m)) :=
        Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₁)
    _ = 2 ^ ((L + 2) * m + (S + (L + 2) * m)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (2 * L ^ 2) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h3 : L = 2 + m + S := rfl
        have h4 : m ≤ L := by omega
        have h5 : S ≤ L * S := Nat.le_mul_of_pos_left S (by omega)
        calc (L + 2) * m + (S + (L + 2) * m) = 2 * L * m + 4 * m + S := by ring
          _ ≤ 2 * L * m + 4 * L + 2 * (L * S) := by omega
          _ = 2 * L * (2 + m + S) := by ring
          _ = 2 * L ^ 2 := by rw [← h3]; ring

theorem MM_le : MM m (ints a) ≤ 2 ^ (3 * inputLength a ^ 2) := by
  set L := inputLength a with hL
  have h₁ := inputLength_ge hm ha
  unfold MM
  calc 8 * m * BB (ints a) ≤ 2 ^ 3 * 2 ^ m * 2 ^ (2 * L ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.lt_two_pow_self).le) (BB_le hm ha)
    _ = 2 ^ (3 + m + 2 * L ^ 2) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (3 * L ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem MM_pow_le (c : ℕ) : MM m (ints a) ^ (c * m) ≤ 2 ^ (3 * c * inputLength a ^ 3) := by
  have h₁ := inputLength_ge hm ha
  calc MM m (ints a) ^ (c * m) ≤ (2 ^ (3 * inputLength a ^ 2)) ^ (c * m) :=
        Nat.pow_le_pow_left (MM_le hm ha) _
    _ = 2 ^ (3 * inputLength a ^ 2 * (c * m)) := by rw [← pow_mul]
    _ ≤ 2 ^ (3 * c * inputLength a ^ 3) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h₂ : m ≤ inputLength a := by omega
        calc 3 * inputLength a ^ 2 * (c * m) = 3 * c * inputLength a ^ 2 * m := by ring
          _ ≤ 3 * c * inputLength a ^ 2 * inputLength a := Nat.mul_le_mul_left _ h₂
          _ = 3 * c * inputLength a ^ 3 := by ring

/-- The common bound for the coefficients. -/
theorem coeff_bound : (4 * m + 8) * (4 * EE m (ints a) * RN m (ints a)) ^ (4 * m + 8) ≤
    2 ^ (3029 * inputLength a ^ 4) := by
  set L := inputLength a with hL
  have h₁ : m + 3 ≤ L := inputLength_ge hm ha
  have hE : EE m (ints a) ≤ 2 ^ (216 * L ^ 3) := MM_pow_le hm ha 72
  have hN : RN m (ints a) ≤ 2 ^ (1 + 540 * L ^ 3) := by
    unfold RN
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (MM_pow_le hm ha 180)
  have h₂ : 4 * EE m (ints a) * RN m (ints a) ≤ 2 ^ (757 * L ^ 3) := by
    calc 4 * EE m (ints a) * RN m (ints a) ≤ 2 ^ 2 * 2 ^ (216 * L ^ 3) * 2 ^ (1 + 540 * L ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hE) hN
      _ = 2 ^ (2 + 216 * L ^ 3 + (1 + 540 * L ^ 3)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (757 * L ^ 3) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have : 3 ≤ L ^ 3 := (by omega : 3 ≤ L).trans (Nat.le_self_pow (by norm_num) L)
          omega
  have h₃ : 4 * m + 8 ≤ 4 * L := by omega
  calc (4 * m + 8) * (4 * EE m (ints a) * RN m (ints a)) ^ (4 * m + 8)
      ≤ 2 ^ (4 * L) * (2 ^ (757 * L ^ 3)) ^ (4 * m + 8) :=
        Nat.mul_le_mul (h₃.trans (Nat.lt_two_pow_self).le) (Nat.pow_le_pow_left h₂ _)
    _ = 2 ^ (4 * L + 757 * L ^ 3 * (4 * m + 8)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (3029 * L ^ 4) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h4 : 757 * L ^ 3 * (4 * m + 8) ≤ 757 * L ^ 3 * (4 * L) := Nat.mul_le_mul_left _ h₃
        have h5 : 4 * L ≤ L ^ 4 := by
          have h6 : 4 ≤ L ^ 3 := (by omega : 4 ≤ L).trans (Nat.le_self_pow (by norm_num) L)
          calc 4 * L ≤ L ^ 3 * L := Nat.mul_le_mul_right _ h6
            _ = L ^ 4 := by ring
        calc 4 * L + 757 * L ^ 3 * (4 * m + 8) ≤ L ^ 4 + 757 * L ^ 3 * (4 * L) := by omega
          _ = 3029 * L ^ 4 := by ring

omit hm ha in
private theorem int_abs_le {F : ℂ[X]} {k : ℕ} (hF : ∀ n, ∃ c : ℤ, F.coeff n = c)
    (hl : l1 F ≤ ((2 ^ k : ℕ) : ℝ)) (n : ℕ) : |(toInt F).coeff n| ≤ 2 ^ k := by
  have h₁ := (norm_coeff_le_l1 F n).trans hl
  rw [← toInt_coeff hF n, Complex.norm_intCast] at h₁
  exact_mod_cast h₁

/-- Every coefficient of the output has at most `3029 ℓ^4` bits besides the sign, where `ℓ` is the
input length. -/
theorem output_size (n : ℕ) : |(numerator a).coeff n| ≤ 2 ^ (3029 * inputLength a ^ 4) ∧
    |(denominator a).coeff n| ≤ 2 ^ (3029 * inputLength a ^ 4) := by
  have h := ints_adm hm ha
  have hE : 1 ≤ EE m (ints a) := h.EE_pos
  have hN : (0 : ℝ) ≤ RN m (ints a) := Nat.cast_nonneg _
  have hE' : (1 : ℝ) ≤ EE m (ints a) := by exact_mod_cast hE
  have hbd : ((4 * m + 8 : ℕ) : ℝ) * (4 * EE m (ints a) * RN m (ints a)) ^ (4 * m + 8) ≤
      ((2 ^ (3029 * inputLength a ^ 4) : ℕ) : ℝ) := by exact_mod_cast coeff_bound hm ha
  constructor
  · refine int_abs_le (numC_int h) ((comb_l1 _ _ _ hE (cen_norm_le h) fun i => ?_).trans ?_) n
    · rw [norm_mul, Complex.norm_natCast]
      have := wei_norm_le h i
      nlinarith
    · push_cast at hbd ⊢; exact hbd
  · refine int_abs_le (denC_int h) ((denV_l1 _ _ _ hE (cen_norm_le h)).trans ?_) n
    refine le_trans ?_ hbd
    refine le_mul_of_one_le_left (by positivity) ?_
    exact_mod_cast (by omega : 1 ≤ 4 * m + 8)

/-- `ε³ / (8B) ≥ 2^(-84 ℓ³)`, where `ℓ` is the input length. So polynomially many binary places are
enough. -/
theorem margin_ge : (1 / 2 : ℝ) ^ (84 * inputLength a ^ 3) ≤ margin a / 4 := by
  have h := ints_adm hm ha
  set L := inputLength a with hL
  have h₁ : m + 3 ≤ L := inputLength_ge hm ha
  have hB0 : (0 : ℝ) < BB (ints a) := by exact_mod_cast h.B_pos
  have hM0 : (0 : ℝ) < MM m (ints a) := by exact_mod_cast h.MM_pos
  have h₂ : 8 * BB (ints a) * MM m (ints a) ^ (27 * m) ≤ 2 ^ (84 * L ^ 3) := by
    calc 8 * BB (ints a) * MM m (ints a) ^ (27 * m)
        ≤ 2 ^ 3 * 2 ^ (2 * L ^ 2) * 2 ^ (3 * 27 * L ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (BB_le hm ha)) (MM_pow_le hm ha 27)
      _ = 2 ^ (3 + 2 * L ^ 2 + 3 * 27 * L ^ 3) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (84 * L ^ 3) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h3 : 3 + 2 * L ^ 2 ≤ 3 * L ^ 3 := by
            have h4 : 3 ≤ L := by omega
            have h5 : 9 ≤ L ^ 2 := by nlinarith
            calc 3 + 2 * L ^ 2 ≤ 3 * L ^ 2 := by omega
              _ ≤ 3 * L ^ 3 := by
                  refine Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by norm_num))
          omega
  have h₃ : margin a / 4 = 1 / ((8 * BB (ints a) * MM m (ints a) ^ (27 * m) : ℕ) : ℝ) := by
    unfold margin eps
    push_cast
    rw [inv_pow, ← pow_mul, show 9 * m * 3 = 27 * m by ring]
    field_simp
    ring
  have h₄ : 0 < 8 * BB (ints a) * MM m (ints a) ^ (27 * m) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) h.B_pos) (Nat.pow_pos h.MM_pos)
  rw [h₃, one_div_pow]
  refine one_div_le_one_div_of_le (by exact_mod_cast h₄) ?_
  exact_mod_cast h₂

/-! ### The target -/

/-- Lemma 5(a): `G` is a reduced fraction with integer coefficients, degree `4m+8`, simple
poles, and no poles in the closed unit disk. -/
theorem target_spec :
    (numerator a).natDegree ≤ 4 * m + 7 ∧ (denominator a).natDegree = 4 * m + 8 ∧
    IsCoprime ((numerator a).map (Int.castRingHom ℂ)) ((denominator a).map (Int.castRingHom ℂ)) ∧
    IsCoprime ((denominator a).map (Int.castRingHom ℂ))
      (derivative ((denominator a).map (Int.castRingHom ℂ))) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → evalC (denominator a) z ≠ 0 := by
  have h := ints_adm hm ha
  have hE := h.EE_pos.ne'
  have hN := h.RN_pos.ne'
  have hNc : (RN m (ints a) : ℂ) ≠ 0 := by exact_mod_cast hN
  have hn : (numerator a).map (Int.castRingHom ℂ) = numC m (ints a) := numI_map h
  have hd : (denominator a).map (Int.castRingHom ℂ) = denC m (ints a) := denI_map h
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro x y hxy
    exact_mod_cast (show ((x : ℤ) : ℂ) = y from hxy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hn]
    exact comb_natDegree hE hN (cen_ne_zero h) _
  · rw [← natDegree_map_eq_of_injective hinj, hd]
    exact denV_natDegree hE hN (cen_ne_zero h)
  · rw [hn, hd]
    exact comb_coprime hE hN (cen_ne_zero h) (cen_injective h)
      fun i => mul_ne_zero hNc (wei_ne_zero h i)
  · rw [hd]
    exact denV_simple hE hN (cen_ne_zero h) (cen_injective h)
  · intro z hz
    unfold evalC
    rw [hd]
    exact denC_ne_zero h hz

theorem target_target : Target (4 * m + 8) (target a) := by
  obtain ⟨h₁, h₂, h₃, _, h₅⟩ := target_spec hm ha
  have hint : ∀ F : ℤ[X], RatCoeffs (F.map (Int.castRingHom ℂ)) := by
    intro F k
    exact ⟨(F.coeff k : ℚ), by rw [coeff_map]; simp⟩
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro x y hxy
    exact_mod_cast (show ((x : ℤ) : ℂ) = y from hxy)
  refine ⟨_, _, hint (numerator a), hint (denominator a), ?_, ?_, h₃, h₅, fun z _ => rfl⟩
  · rw [natDegree_map_eq_of_injective hinj]; omega
  · rw [natDegree_map_eq_of_injective hinj]; exact h₂

/-! ### The optimal error -/

theorem target_bounded {z : ℂ} (hz : ‖z‖ = 1) : ‖target a z‖ ≤ 3 := by
  have h := ints_adm hm ha
  have hε := h.eps_pos
  haveI : Nonempty (Grid m) := ⟨.inr (true, 1)⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Grid m => ‖z - point m (eps m (ints a)) i‖)
  have h₁ := G_near h (rounded_approx h) hz i hi
  rw [← target_eq hm ha hz] at h₁
  have h₂ := value_norm_le h i
  have hρ : (0 : ℝ) < eps m (ints a) ^ 8 := by positivity
  have h₃ : ‖peak (eps m (ints a)) (point m (eps m (ints a)) i) z‖ ≤ 1 := by
    have h4 := kernel_sq hρ (conj_mul_norm (point_norm m (eps m (ints a)) i) hz)
    push_cast at h4
    change ‖peak (eps m (ints a)) (point m (eps m (ints a)) i) z‖ ^ 2 + _ ≤ 1 at h4
    refine le_of_sq_le_sq ?_ zero_le_one
    nlinarith [sq_nonneg ‖1 - peak (eps m (ints a)) (point m (eps m (ints a)) i) z‖]
  have h₅ : ‖target a z‖ ≤ ‖target a z - value m (ints a) i *
      peak (eps m (ints a)) (point m (eps m (ints a)) i) z‖ + ‖value m (ints a) i *
      peak (eps m (ints a)) (point m (eps m (ints a)) i) z‖ := by
    have := norm_add_le (target a z - value m (ints a) i *
      peak (eps m (ints a)) (point m (eps m (ints a)) i) z) (value m (ints a) i *
      peak (eps m (ints a)) (point m (eps m (ints a)) i) z)
    rwa [sub_add_cancel] at this
  rw [norm_mul (value m (ints a) i)] at h₅
  have h₆ : ‖value m (ints a) i‖ * ‖peak (eps m (ints a)) (point m (eps m (ints a)) i) z‖ ≤ 2 * 1 :=
    mul_le_mul h₂ h₃ (norm_nonneg _) (by norm_num)
  have h₇ : eps m (ints a) ^ 5 ≤ 1 := pow_le_one₀ hε.le (h.eps_lt.trans (by norm_num))
  linarith

omit hm ha in
theorem feasible_bddBelow (m : ℕ) (e c : Bool) (G : ℂ → ℂ) : BddBelow (boundsVersion m e c G) :=
  ⟨0, fun _ hr => hr.1⟩

theorem feasible_nonempty (e c : Bool) : (boundsVersion m e c (target a)).Nonempty := by
  refine ⟨4, by norm_num, X ^ m, 1, by simp, by simp, fun _ => ⟨isCoprime_one_right, by simp⟩,
    fun _ k => ⟨?_, ?_⟩, by simp, fun z hz => ?_⟩
  · rw [coeff_X_pow]; split_ifs <;> simp
  · rw [coeff_one]; split_ifs <;> simp
  · rw [eval_pow, eval_X, eval_one, div_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow]
    linarith [target_bounded hm ha hz]

/-! ### The main theorem -/

theorem yes_case (hs : ProductPartition a) : StrictFit m (1 - margin a) (target a) :=
  strictFit_of_split hm ha (prim_good ha) (rounded_approx (ints_adm hm ha))
    (fun _ hz => target_eq hm ha hz) hs

theorem no_case (hf : FitsUnstable m (target a)) : ProductPartition a :=
  split_of_fits hm ha (prim_good ha) (rounded_approx (ints_adm hm ha))
    (fun _ hz => target_eq hm ha hz) hf

theorem optimum_yes (e c : Bool) (hs : ProductPartition a) :
    optimumVersion m e c (target a) ≤ 1 - margin a := by
  obtain ⟨P, Q, hPr, hQr, hP, hQ, hcop, hst, hfit⟩ := yes_case hm ha hs
  exact csInf_le (feasible_bddBelow m e c _) ⟨(norm_nonneg _).trans (hfit 1 norm_one), P, Q,
    hP.le, hQ, fun _ => ⟨hcop, by rw [hP, max_eq_left hQ]⟩,
    fun _ k => ⟨hPr.im_eq_zero k, hQr.im_eq_zero k⟩, hst, hfit⟩

theorem optimum_no (e c : Bool) (hs : ¬ ProductPartition a) :
    1 ≤ optimumVersion m e c (target a) := by
  refine le_csInf (feasible_nonempty hm ha e c) ?_
  rintro r ⟨_, P, Q, hP, hQ, _, _, hst, hfit⟩
  by_contra! hr
  exact hs (no_case hm ha ⟨P, Q, hP, hQ, fun z hz => hst z hz.le,
    fun z hz => (hfit z hz).trans hr.le⟩)

/-- **Main theorem.** The input consists of `m ≥ 1` integers `a_i ≥ 2`. The map
`a ↦ (numerator a, denominator a, m)` sends it to an instance of the approximation problem.

* Let `ℓ` be the input length. The auxiliary primes are at most `4 ℓ²`, and the coefficients
  are integers with at most `3029 ℓ^4` bits.
* `G = numerator / denominator` is reduced, has degree `4m+8`, simple poles, and no poles in the
  closed unit disk.
* A split exists if and only if some stable rational function of degree at most `m` approximates
  `G` with error at most one on the unit circle. The same holds if the degree must be exactly
  `m`, if the coefficients must be real, or both, and also without stability.
* In the yes case a reduced approximation with rational coefficients and exact degree `m` has
  error at most `1 - ε³ / (2B)`. In the no case the infimum of the errors is at least one, for
  each of the four versions of the problem. -/
theorem verified_reduction :
    let ℓ := inputLength a
    let G := target a
    (∀ i, prim a i ≤ 4 * ℓ ^ 2) ∧
    (∀ n, |(numerator a).coeff n| ≤ 2 ^ (3029 * ℓ ^ 4) ∧
      |(denominator a).coeff n| ≤ 2 ^ (3029 * ℓ ^ 4)) ∧
    Target (4 * m + 8) G ∧
    ((numerator a).natDegree ≤ 4 * m + 7 ∧ (denominator a).natDegree = 4 * m + 8 ∧
      IsCoprime ((numerator a).map (Int.castRingHom ℂ))
        ((denominator a).map (Int.castRingHom ℂ)) ∧
      IsCoprime ((denominator a).map (Int.castRingHom ℂ))
        (derivative ((denominator a).map (Int.castRingHom ℂ))) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → evalC (denominator a) z ≠ 0) ∧
    (ProductPartition a ↔ Fits m G) ∧
    (∀ exactDegree realCoeffs : Bool, ProductPartition a ↔ FitsVersion m exactDegree realCoeffs G) ∧
    (ProductPartition a ↔ FitsUnstable m G) ∧
    (ProductPartition a ↔ StrictFit m (1 - margin a) G) ∧
    0 < margin a ∧ (1 / 2 : ℝ) ^ (84 * ℓ ^ 3) ≤ margin a / 4 ∧
    ∀ exactDegree realCoeffs : Bool,
      (ProductPartition a → optimumVersion m exactDegree realCoeffs G ≤ 1 - margin a) ∧
      (¬ ProductPartition a → 1 ≤ optimumVersion m exactDegree realCoeffs G) := by
  have hpos := margin_pos hm ha
  have hr : 1 - margin a ≤ 1 := by linarith
  refine ⟨prim_le ha, output_size hm ha, target_target hm ha, target_spec hm ha, ?_,
    fun e c => ?_, ?_, ?_, hpos, margin_ge hm ha,
    fun e c => ⟨optimum_yes hm ha e c, optimum_no hm ha e c⟩⟩
  · exact ⟨fun hs => ((yes_case hm ha hs).version hr false false).fits,
      fun hf => no_case hm ha hf.unstable⟩
  · exact ⟨fun hs => (yes_case hm ha hs).version hr e c,
      fun hf => no_case hm ha hf.fits.unstable⟩
  · exact ⟨fun hs => ((yes_case hm ha hs).version hr false false).fits.unstable, no_case hm ha⟩
  · exact ⟨yes_case hm ha,
      fun hf => no_case hm ha (hf.version hr false false).fits.unstable⟩

/-- Corollary 14: a number `v` that differs from the optimal error by at most `ε³ / (8B)` decides
Product Partition. This holds for each of the four versions of the problem. -/
theorem read_approximate_value (e c : Bool) (v : ℝ)
    (hv : |v - optimumVersion m e c (target a)| ≤ margin a / 4) :
    ProductPartition a ↔ v < 1 - margin a / 2 := by
  have hpos := margin_pos hm ha
  rw [abs_le] at hv
  constructor
  · intro hs
    linarith [optimum_yes hm ha e c hs, hv.2]
  · intro hlt
    by_contra hs
    linarith [optimum_no hm ha e c hs, hv.1]

/-- Corollary 14 in terms of binary places: it is enough that `v` differs from the optimal error by
at most `2^(-k)` with `k ≥ 84 ℓ³`, where `ℓ` is the input length. -/
theorem read_binary_places (e c : Bool) {k : ℕ} (hk : 84 * inputLength a ^ 3 ≤ k) (v : ℝ)
    (hv : |v - optimumVersion m e c (target a)| ≤ (1 / 2) ^ k) :
    ProductPartition a ↔ v < 1 - margin a / 2 :=
  read_approximate_value hm ha e c v <| hv.trans <|
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (margin_ge hm ha)

/-- Any correct Boolean decider for the approximation problem decides Product Partition when it
is applied to the output of the reduction. -/
theorem decision_transfer (decider : ℤ[X] → ℤ[X] → Bool)
    (correct : ∀ U V : ℤ[X], Target (4 * m + 8) (fun z => evalC U z / evalC V z) →
      (decider U V = true ↔ Fits m fun z => evalC U z / evalC V z)) :
    decider (numerator a) (denominator a) = true ↔ ProductPartition a := by
  obtain ⟨_, _, ht, _, hf, _⟩ := verified_reduction hm ha
  exact (correct _ _ ht).trans hf.symm

end Reduction

end HinfSimple
