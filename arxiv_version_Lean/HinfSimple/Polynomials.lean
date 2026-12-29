import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials: the coefficient norm, the reversed polynomial, Lagrange interpolation

* `l1 F` is the sum of the moduli of the coefficients, written `‖F‖₁` in the paper.
* `star m F` is the polynomial `F*(z) = z^m conj (F (1 / conj z))`.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

/-! ## The coefficient norm -/

/-- The sum of the moduli of the coefficients, `‖F‖₁` in the paper. -/
noncomputable def l1 (F : ℂ[X]) : ℝ := ∑ i ∈ F.support, ‖F.coeff i‖

theorem l1_eq_range {F : ℂ[X]} {n : ℕ} (h : F.natDegree < n) :
    l1 F = ∑ i ∈ range n, ‖F.coeff i‖ := by
  unfold l1
  refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · exact mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt h)
  · rw [notMem_support_iff.mp hi, norm_zero]

theorem l1_nonneg (F : ℂ[X]) : 0 ≤ l1 F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem l1_zero : l1 0 = 0 := by simp [l1]

theorem l1_pos {F : ℂ[X]} (h : F ≠ 0) : 0 < l1 F := by
  refine Finset.sum_pos (fun i hi => ?_) (nonempty_support_iff.mpr h)
  exact norm_pos_iff.mpr (mem_support_iff.mp hi)

theorem norm_coeff_le_l1 (F : ℂ[X]) (i : ℕ) : ‖F.coeff i‖ ≤ l1 F := by
  by_cases h : i ∈ F.support
  · exact Finset.single_le_sum (f := fun i => ‖F.coeff i‖) (fun _ _ => norm_nonneg _) h
  · rw [notMem_support_iff.mp h, norm_zero]; exact l1_nonneg F

theorem l1_add_le (F G : ℂ[X]) : l1 (F + G) ≤ l1 F + l1 G := by
  have h₁ : F.natDegree < max F.natDegree G.natDegree + 1 := by omega
  have h₂ : G.natDegree < max F.natDegree G.natDegree + 1 := by omega
  have h₃ : (F + G).natDegree < max F.natDegree G.natDegree + 1 :=
    (natDegree_add_le F G).trans_lt (Nat.lt_succ_self _)
  rw [l1_eq_range h₁, l1_eq_range h₂, l1_eq_range h₃, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact norm_add_le _ _

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (l1_add_le _ _).trans (by linarith)

theorem l1_C_mul (c : ℂ) (F : ℂ[X]) : l1 (C c * F) = ‖c‖ * l1 F := by
  have h : (C c * F).natDegree < F.natDegree + 1 :=
    (natDegree_C_mul_le c F).trans_lt (Nat.lt_succ_self _)
  rw [l1_eq_range h, l1_eq_range (Nat.lt_succ_self F.natDegree), mul_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul, norm_mul]

theorem l1_X_pow_mul (n : ℕ) (F : ℂ[X]) : l1 (X ^ n * F) = l1 F := by
  have h : (X ^ n * F).natDegree < n + (F.natDegree + 1) := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]; omega
  rw [l1_eq_range h, l1_eq_range (Nat.lt_succ_self F.natDegree), sum_range_add]
  rw [sum_eq_zero (fun i hi => ?_), zero_add]
  · refine sum_congr rfl fun i _ => ?_
    rw [add_comm n i, coeff_X_pow_mul]
  · rw [coeff_X_pow_mul', if_neg (not_le.mpr (mem_range.mp hi)), norm_zero]

theorem l1_mul_le (F G : ℂ[X]) : l1 (F * G) ≤ l1 F * l1 G := by
  have h : F * G = ∑ i ∈ F.support, C (F.coeff i) * (X ^ i * G) := by
    conv_lhs => rw [F.as_sum_support_C_mul_X_pow, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc]
  rw [h]
  refine (l1_sum_le _ _).trans (le_of_eq ?_)
  rw [l1, sum_mul]
  exact sum_congr rfl fun i _ => by rw [l1_C_mul, l1_X_pow_mul]

theorem l1_one : l1 1 = 1 := by
  rw [l1_eq_range (n := 1) (by simp)]; simp

theorem l1_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    l1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_one]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

theorem l1_linear (a c : ℂ) : l1 (C a * X + C c) = ‖a‖ + ‖c‖ := by
  rw [l1_eq_range (n := 2) (natDegree_linear_le.trans_lt (by norm_num))]
  simp [sum_range_succ, coeff_X, coeff_C, add_comm]

theorem l1_X_sub_C (c : ℂ) : l1 (X - C c) = 1 + ‖c‖ := by
  have : (X - C c : ℂ[X]) = C 1 * X + C (-c) := by simp [sub_eq_add_neg]
  rw [this, l1_linear]; simp

/-- On the closed unit disk a polynomial is bounded by its coefficient norm. -/
theorem norm_eval_le (F : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖F.eval z‖ ≤ l1 F := by
  rw [eval_eq_sum, Polynomial.sum_def, l1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem norm_pow_sub_pow_le' {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (i : ℕ) :
    ‖z ^ i - w ^ i‖ ≤ i * ‖z - w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : z ^ (i + 1) - w ^ (i + 1) = z * (z ^ i - w ^ i) + (z - w) * w ^ i := by ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h₁ : ‖z‖ * ‖z ^ i - w ^ i‖ ≤ 1 * (i * ‖z - w‖) :=
      mul_le_mul hz ih (norm_nonneg _) zero_le_one
    have h₂ : ‖z - w‖ * ‖w‖ ^ i ≤ ‖z - w‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    push_cast
    linarith

/-- A polynomial of degree at most `m` has Lipschitz constant `m ‖F‖₁` on the disk. -/
theorem norm_eval_sub_le {F : ℂ[X]} {m : ℕ} (hF : F.natDegree ≤ m) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖F.eval z - F.eval w‖ ≤ m * ‖z - w‖ * l1 F := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← sum_sub_distrib,
    l1, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_pow_sub_pow_le' hz hw i).trans ?_) (norm_nonneg _)
  have : (i : ℝ) ≤ m := by exact_mod_cast (le_natDegree_of_mem_supp i hi).trans hF
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-! ## The reversed polynomial -/

/-- `F*(z) = z^m conj (F (1 / conj z))`, as a polynomial of degree at most `m`. -/
noncomputable def star (m : ℕ) (F : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (m + 1), C (conj (F.coeff (m - i))) * X ^ i

theorem star_natDegree (m : ℕ) (F : ℂ[X]) : (star m F).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.mp hi
  omega

theorem star_coeff {m : ℕ} (F : ℂ[X]) {i : ℕ} (hi : i ≤ m) :
    (star m F).coeff i = conj (F.coeff (m - i)) := by
  unfold star
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega))]

theorem l1_star {m : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ m) : l1 (star m F) = l1 F := by
  rw [l1_eq_range (Nat.lt_succ_of_le (star_natDegree m F)), l1_eq_range (Nat.lt_succ_of_le hF),
    ← sum_range_reflect (fun i => ‖F.coeff i‖)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [star_coeff F (by omega), Complex.norm_conj]
  congr 2

/-- On the unit circle `F*(z) = z^m conj (F z)`. -/
theorem star_eval_circle {m : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    (star m F).eval z = z ^ m * conj (F.eval z) := by
  have hc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (star_natDegree m F)),
    eval_eq_sum_range' (Nat.lt_succ_of_le hF), map_sum, mul_sum,
    ← sum_range_reflect (fun i => z ^ m * conj (F.coeff i * z ^ i))]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have he : m + 1 - 1 - i = m - i := by omega
  rw [star_coeff F hi', he, map_mul, map_pow]
  have h : z ^ m * conj z ^ (m - i) = z ^ i := by
    conv_lhs => rw [show m = i + (m - i) by omega]
    rw [pow_add, show i + (m - i) - i = m - i by omega, mul_assoc, ← mul_pow, hc, one_pow, mul_one]
  rw [mul_left_comm, h]

/-! ## Lagrange interpolation -/

/-- A polynomial of degree at most `m` that is at most `τ` in modulus at `m + 1` numbers
in the unit disk with mutual distances at least `1 / B` has coefficient norm at most
`(m + 1) (2 B)^m τ`. -/
theorem l1_le_of_small {ι : Type*} [DecidableEq ι] {m : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ m)
    (s : Finset ι) (hs : s.card = m + 1) (y : ι → ℂ) {B τ : ℝ} (hB : 0 < B)
    (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / B ≤ ‖y i - y j‖)
    (hτ : ∀ i ∈ s, ‖F.eval (y i)‖ ≤ τ) :
    l1 F ≤ (m + 1) * (2 * B) ^ m * τ := by
  have hinj : Set.InjOn y s := by
    intro i hi j hj hij
    by_contra hne
    have := hsep i hi j hj hne
    rw [hij, sub_self, norm_zero] at this
    exact absurd this (not_le.mpr (by positivity))
  have hdeg : F.degree < (s.card : WithBot ℕ) := by
    refine (degree_le_natDegree).trans_lt ?_
    rw [hs]
    exact_mod_cast Nat.lt_succ_of_le hF
  have hbasis : ∀ i ∈ s, l1 (Lagrange.basis s y i) ≤ (2 * B) ^ m := by
    intro i hi
    unfold Lagrange.basis
    refine (l1_prod_le _ _).trans ?_
    have hcard : (s.erase i).card = m := by rw [card_erase_of_mem hi, hs]; rfl
    rw [← hcard, ← prod_const]
    refine prod_le_prod (fun _ _ => l1_nonneg _) fun j hj => ?_
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    unfold Lagrange.basisDivisor
    rw [l1_C_mul, l1_X_sub_C, norm_inv]
    have h₁ := hsep i hi j hj (Ne.symm hji)
    have h₂ : ‖y i - y j‖⁻¹ ≤ B := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) h₁) hB, ← one_div]; exact h₁
    calc ‖y i - y j‖⁻¹ * (1 + ‖y j‖) ≤ B * (1 + 1) := by
          have := hy j hj
          have h0 := norm_nonneg (y j)
          gcongr
      _ = 2 * B := by ring
  have hτ0 : 0 ≤ τ := by
    obtain ⟨i, hi⟩ : s.Nonempty := card_pos.mp (by omega)
    exact (norm_nonneg _).trans (hτ i hi)
  rw [Lagrange.eq_interpolate hinj hdeg, Lagrange.interpolate_apply]
  refine (l1_sum_le _ _).trans ?_
  calc ∑ i ∈ s, l1 (C (F.eval (y i)) * Lagrange.basis s y i)
      ≤ ∑ _i ∈ s, τ * (2 * B) ^ m := by
        refine sum_le_sum fun i hi => ?_
        rw [l1_C_mul]
        exact mul_le_mul (hτ i hi) (hbasis i hi) (l1_nonneg _) hτ0
    _ = (m + 1) * (2 * B) ^ m * τ := by
        rw [sum_const, hs, nsmul_eq_mul]; push_cast; ring

end HinfSimple
