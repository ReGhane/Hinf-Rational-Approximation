import HinfSimple.Polynomials
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The solutions of `z^(4m+2) = -1`

* `root m j` are the `4m+2` solutions, equally spaced on the unit circle.
* `root_sum`: the sum of the `e`-th powers of the solutions is zero unless `4m+2` divides `e`.
* `norm_coeff_le_of_root`: the coefficients of a polynomial of degree at most `4m+1` are
  averages over the solutions, so they are bounded by the maximum over the solutions.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

/-- The `4m+2` solutions of `z^(4m+2) = -1`. -/
noncomputable def root (m : ℕ) (j : Fin (4 * m + 2)) : ℂ :=
  Complex.exp ((((2 * (j : ℕ) + 1) * Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I)

theorem root_norm (m : ℕ) (j : Fin (4 * m + 2)) : ‖root m j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem root_ne_zero (m : ℕ) (j : Fin (4 * m + 2)) : root m j ≠ 0 := Complex.exp_ne_zero _

theorem root_pow (m : ℕ) (j : Fin (4 * m + 2)) : root m j ^ (4 * m + 2) = -1 := by
  rw [root, ← Complex.exp_nat_mul]
  have h : ((4 * m + 2 : ℕ) : ℂ) *
      ((((2 * (j : ℕ) + 1) * Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I)
      = (j : ℕ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    have : (4 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (4 * m + 2 : ℕ) ≠ 0 by omega)
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- `z^(2m+1)` is `i` or `-i` at each solution. -/
theorem root_half (m : ℕ) (j : Fin (4 * m + 2)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ root m j ^ (2 * m + 1) = s * Complex.I := by
  have h : (root m j ^ (2 * m + 1) - Complex.I) * (root m j ^ (2 * m + 1) + Complex.I) = 0 := by
    have h₁ : root m j ^ (2 * m + 1) * root m j ^ (2 * m + 1) = -1 := by
      rw [← pow_add, show 2 * m + 1 + (2 * m + 1) = 4 * m + 2 by ring, root_pow]
    have h₂ : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination h₁ - h₂
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨1, Or.inl rfl, by rw [sub_eq_zero.mp h]; simp⟩
  · exact ⟨-1, Or.inr rfl, by rw [eq_neg_of_add_eq_zero_left h]; simp⟩

/-- `exp (2 π i e / n) = 1` only if `n` divides `e`. -/
theorem dvd_of_exp_eq_one {n : ℕ} (hn : 0 < n) (e : ℤ)
    (h : Complex.exp (((e * (2 * Real.pi) / n : ℝ) : ℂ) * Complex.I) = 1) : (n : ℤ) ∣ e := by
  have h₁ : Real.cos (e * (2 * Real.pi) / n) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, h, Complex.one_re]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h₁
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp := Real.pi_pos.ne'
  have h₂ : (e : ℝ) = n * k := by
    field_simp at hk
    linarith
  exact ⟨k, by exact_mod_cast h₂⟩

private theorem root_eq (m : ℕ) (j : Fin (4 * m + 2)) :
    root m j = Complex.exp (((Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((((1 : ℤ) * (2 * Real.pi) / (4 * m + 2 : ℕ) : ℝ) : ℂ) * Complex.I) ^ (j : ℕ) := by
  rw [root, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The power sums over the solutions of `z^(4m+2) = -1` vanish. -/
theorem root_sum {m e : ℕ} (h : ¬ (4 * m + 2) ∣ e) : ∑ j, root m j ^ e = 0 := by
  set w := Complex.exp (((Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I) with hw
  set q := Complex.exp ((((1 : ℤ) * (2 * Real.pi) / (4 * m + 2 : ℕ) : ℝ) : ℂ) * Complex.I) with hq
  have hn : ((4 * m + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 4 * m + 2 ≠ 0 by omega)
  have h₁ : ∀ j : Fin (4 * m + 2), root m j ^ e = w ^ e * (q ^ e) ^ (j : ℕ) := by
    intro j
    rw [root_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) e]
  have h₂ : q ^ e ≠ 1 := by
    intro hh
    apply h
    have := dvd_of_exp_eq_one (n := 4 * m + 2) (by omega) (e : ℤ) (by
      rw [← hh, hq, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring)
    exact_mod_cast this
  have h₃ : (q ^ e) ^ (4 * m + 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have : q ^ (4 * m + 2) = 1 := by
      rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
      congr 1
      have hn' : ((4 * m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
      push_cast at hn' ⊢
      field_simp
    rw [this, one_pow]
  simp_rw [h₁]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (q ^ e) ^ j), geom_sum_eq h₂, h₃, sub_self,
    zero_div, mul_zero]

theorem root_injective (m : ℕ) : Function.Injective (root m) := by
  intro i j hij
  have h : Complex.exp (((((i : ℕ) - (j : ℕ) : ℤ) * (2 * Real.pi) / (4 * m + 2 : ℕ) : ℝ) : ℂ) *
      Complex.I) = 1 := by
    have h₁ : (((((i : ℕ) - (j : ℕ) : ℤ) * (2 * Real.pi) / (4 * m + 2 : ℕ) : ℝ) : ℂ) * Complex.I)
        = ((((2 * (i : ℕ) + 1) * Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I)
          - ((((2 * (j : ℕ) + 1) * Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h₁, Complex.exp_sub]
    change root m i / root m j = 1
    rw [hij, div_self (root_ne_zero m j)]
  obtain ⟨k, hk⟩ := dvd_of_exp_eq_one (n := 4 * m + 2) (by omega) _ h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have hk0 : k = 0 := by
    push_cast at hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h0
    · have : (4 * (m : ℤ) + 2) * k ≤ -(4 * m + 2) := by nlinarith
      omega
    · have : (4 * (m : ℤ) + 2) ≤ (4 * m + 2) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  omega

/-- The coefficients of a polynomial of degree at most `4m+1` are averages over the solutions
of `z^(4m+2) = -1`. So the maximum over the solutions bounds every coefficient. -/
theorem norm_coeff_le_of_root {m : ℕ} {F : ℂ[X]} (hF : F.natDegree < 4 * m + 2) {η : ℝ}
    (h : ∀ j, ‖F.eval (root m j)‖ ≤ η) (i : ℕ) : ‖F.coeff i‖ ≤ η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (h ⟨0, by omega⟩)
  by_cases hi : 4 * m + 2 ≤ i
  · rw [coeff_eq_zero_of_natDegree_lt (hF.trans_le hi), norm_zero]; exact hη
  push_neg at hi
  have h₁ : ∑ j, root m j ^ (4 * m + 2 - i) * F.eval (root m j) =
      -((4 * m + 2 : ℕ) : ℂ) * F.coeff i := by
    calc ∑ j, root m j ^ (4 * m + 2 - i) * F.eval (root m j)
        = ∑ j, ∑ l ∈ range (4 * m + 2), F.coeff l * root m j ^ (4 * m + 2 - i + l) := by
          refine sum_congr rfl fun j _ => ?_
          rw [eval_eq_sum_range' hF, mul_sum]
          exact sum_congr rfl fun l _ => by rw [pow_add]; ring
      _ = ∑ l ∈ range (4 * m + 2), F.coeff l * ∑ j, root m j ^ (4 * m + 2 - i + l) := by
          rw [sum_comm]
          exact sum_congr rfl fun l _ => by rw [mul_sum]
      _ = F.coeff i * ∑ j, root m j ^ (4 * m + 2 - i + i) := by
          refine sum_eq_single i (fun l hl hli => ?_) (fun hh => ?_)
          · have hl' := mem_range.mp hl
            rw [root_sum, mul_zero]
            rintro ⟨k, hk⟩
            have : k = 1 := by
              have h1 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
              have h2 : k < 2 := by
                by_contra hc
                have := Nat.mul_le_mul_left (4 * m + 2) (not_lt.mp hc)
                omega
              omega
            subst this
            omega
          · exact absurd (mem_range.mpr hi) hh
      _ = -((4 * m + 2 : ℕ) : ℂ) * F.coeff i := by
          rw [show 4 * m + 2 - i + i = 4 * m + 2 by omega]
          simp only [root_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h₂ : ((4 * m + 2 : ℕ) : ℝ) * ‖F.coeff i‖ ≤ ((4 * m + 2 : ℕ) : ℝ) * η := by
    have : ((4 * m + 2 : ℕ) : ℝ) * ‖F.coeff i‖ =
        ‖∑ j, root m j ^ (4 * m + 2 - i) * F.eval (root m j)‖ := by
      rw [h₁, norm_mul, norm_neg, Complex.norm_natCast]
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖root m j ^ (4 * m + 2 - i) * F.eval (root m j)‖ ≤ ∑ _j : Fin (4 * m + 2), η := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_pow, root_norm, one_pow, one_mul]
          exact h j
      _ = ((4 * m + 2 : ℕ) : ℝ) * η := by simp
  exact le_of_mul_le_mul_left h₂ (by exact_mod_cast (show 0 < 4 * m + 2 by omega))

/-! ## Distances -/

/-- An `n`-th root of unity other than one has distance at least `1 / n` from one. -/
theorem dist_one_of_pow_eq_one {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : ‖w‖ = 1) (h : w ^ n = 1)
    (h1 : w ≠ 1) : 1 / (n : ℝ) ≤ ‖1 - w‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ∑ t ∈ range n, w ^ t = 0 := by rw [geom_sum_eq h1, h, sub_self, zero_div]
  have h₁ : ((n : ℕ) : ℂ) = ∑ t ∈ range n, (1 - w ^ t) := by
    rw [sum_sub_distrib, hs, sub_zero]; simp
  have h₂ : (n : ℝ) ≤ n * (n * ‖1 - w‖) := by
    calc (n : ℝ) = ‖((n : ℕ) : ℂ)‖ := (Complex.norm_natCast n).symm
      _ = ‖∑ t ∈ range n, (1 - w ^ t)‖ := by rw [← h₁]
      _ ≤ ∑ t ∈ range n, ‖1 - w ^ t‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ range n, (n * ‖1 - w‖) := by
          refine sum_le_sum fun t ht => ?_
          have h3 := norm_pow_sub_pow_le' (z := 1) (w := w) (by simp) hw.le t
          rw [one_pow] at h3
          refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact_mod_cast (mem_range.mp ht).le
      _ = n * (n * ‖1 - w‖) := by simp
  rw [div_le_iff₀ hn']
  nlinarith

/-- An `n`-th root of `-1` has distance at least `2 / n` from one. -/
theorem dist_one_of_pow_eq_neg_one {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : ‖w‖ = 1) (h : w ^ n = -1) :
    2 / (n : ℝ) ≤ ‖1 - w‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := norm_pow_sub_pow_le' (z := 1) (w := w) (by simp) hw.le n
  rw [one_pow, h, sub_neg_eq_add, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₁
  rw [div_le_iff₀ hn', mul_comm]
  exact h₁

theorem conj_mul_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

theorem root_dist {m : ℕ} {i j : Fin (4 * m + 2)} (hij : i ≠ j) :
    1 / (4 * m + 2 : ℝ) ≤ ‖root m i - root m j‖ := by
  have hj := conj_mul_self_of_norm (root_norm m j)
  have hw : ‖root m i * conj (root m j)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, root_norm, root_norm, one_mul]
  have hp : (root m i * conj (root m j)) ^ (4 * m + 2) = 1 := by
    rw [mul_pow, ← map_pow, root_pow, root_pow]; simp
  have hne : root m i * conj (root m j) ≠ 1 := by
    intro h
    apply hij
    apply root_injective m
    have h2 : root m i * conj (root m j) * root m j = 1 * root m j := by rw [h]
    rw [mul_assoc, mul_comm (conj (root m j)), hj, mul_one, one_mul] at h2
    exact h2
  have h := dist_one_of_pow_eq_one (by omega : 0 < 4 * m + 2) hw hp hne
  have he : ‖root m i - root m j‖ = ‖1 - root m i * conj (root m j)‖ := by
    have : root m i - root m j = -(root m j * (1 - root m i * conj (root m j))) := by
      linear_combination (-root m i) * hj
    rw [this, norm_neg, norm_mul, root_norm, one_mul]
  rw [he]
  push_cast at h
  exact h

/-- The solutions of `z^(4m+2) = -1` keep distance `2 / (4m+2)` from `1` and `-1`. -/
theorem root_dist_sign {m : ℕ} (i : Fin (4 * m + 2)) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    2 / (4 * m + 2 : ℝ) ≤ ‖root m i - s‖ := by
  have hn : 0 < 4 * m + 2 := by omega
  rcases hs with rfl | rfl
  · have h := dist_one_of_pow_eq_neg_one hn (root_norm m i) (root_pow m i)
    rw [norm_sub_rev]; push_cast at h; exact h
  · have h := dist_one_of_pow_eq_neg_one hn (w := -root m i) (by rw [norm_neg, root_norm])
      (by rw [neg_pow, root_pow, show 4 * m + 2 = 2 * (2 * m + 1) by ring, pow_mul]; simp)
    rw [sub_neg_eq_add] at h
    push_cast at h
    rw [sub_neg_eq_add, add_comm (root m i)]
    exact h

/-- Short arcs: upper bound for the chord. -/
theorem norm_exp_sub_one_le_two {t : ℝ} (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ 2 * |t| := by
  have hn : ‖(t : ℂ) * Complex.I‖ = |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.norm_exp_sub_one_le (x := (t : ℂ) * Complex.I) (by rw [hn]; exact ht)
  rwa [hn] at h

/-- Short arcs: lower bound for the chord. -/
theorem half_le_norm_exp_sub_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t| / 2 ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
  have hn : ‖(t : ℂ) * Complex.I‖ = |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := (t : ℂ) * Complex.I) (by rw [hn]; linarith)
  rw [hn] at h
  have h₂ : ‖(t : ℂ) * Complex.I‖ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ +
      ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ := by
    have := norm_sub_le (Complex.exp ((t : ℂ) * Complex.I) - 1)
      (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)
    rwa [sub_sub_cancel] at this
  rw [hn] at h₂
  nlinarith [abs_nonneg t]

end HinfSimple
