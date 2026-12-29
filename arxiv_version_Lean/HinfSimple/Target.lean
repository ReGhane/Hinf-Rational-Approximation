import HinfSimple.Reverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Lemma 5(a): `G` has integer coefficients of bounded size, degree `4m+8`, simple poles, and is
stable

The centers and weights are rounded to multiples of `1 / N`. Write `E = ε^(-8)`. Then
`G = U / V` with `V = ∏ L_i`, `L_i = (E + 1) N - E N C_i z` and `U = ∑ N D_i ∏_{j ≠ i} L_j`.
All coefficients are integers because conjugate grid points get conjugate numbers.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

/-! ## Conjugate grid points -/

/-- The name of the conjugate grid point. -/
def bar {m : ℕ} : Grid m → Grid m
  | .inl j => .inl j.rev
  | .inr (s, t) => .inr (s, t.rev)

theorem bar_bar {m : ℕ} (i : Grid m) : bar (bar i) = i := by
  rcases i with j | ⟨s, t⟩ <;> simp [bar]

/-- Conjugation as a permutation of the grid points. -/
def barE (m : ℕ) : Equiv.Perm (Grid m) := ⟨bar, bar, bar_bar, bar_bar⟩

theorem root_rev {m : ℕ} (j : Fin (4 * m + 2)) : root m j.rev = conj (root m j) := by
  unfold root
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hj : (j : ℕ) + 1 ≤ 4 * m + 2 := j.isLt
  have h₁ : ((j.rev : ℕ) : ℝ) = 4 * m + 2 - (j + 1) := by
    rw [Fin.val_rev, Nat.cast_sub hj]; push_cast; ring
  have h₂ : ((((2 * ((j.rev : ℕ) : ℝ) + 1) * Real.pi / (4 * m + 2) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I +
      ((((2 * (j : ℕ) + 1) * Real.pi / (4 * m + 2) : ℝ) : ℂ) * -Complex.I) := by
    rw [h₁]
    have : (4 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (4 * m + 2 : ℕ) ≠ 0 by omega)
    push_cast
    field_simp
    ring
  rw [h₂, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

theorem point_bar {m : ℕ} (ε : ℝ) (i : Grid m) : point m ε (bar i) = conj (point m ε i) := by
  rcases i with j | ⟨s, t⟩
  · exact root_rev j
  · unfold bar point
    simp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2
    have : (((t.rev : ℕ) : ℝ) - 1) = -(((t : ℕ) : ℝ) - 1) := by
      fin_cases t <;> simp [Fin.rev] <;> norm_num
    rw [this]
    push_cast
    ring

variable {κ : Type*} [Fintype κ]

theorem RR_conj (m : ℕ) (b : κ → ℕ) (z : ℂ) : RR m b (conj z) = conj (RR m b z) := by
  unfold RR
  rw [map_mul, map_inv₀, map_pow, map_prod]
  simp only [map_sub, Complex.conj_ofReal]

theorem value_bar {m : ℕ} {b : κ → ℕ} (i : Grid m) : value m b (bar i) = conj (value m b i) := by
  rcases i with j | ⟨s, t⟩
  · unfold bar value
    simp only
    rw [root_rev, RR_conj, Complex.norm_conj]
    simp only [map_mul, map_add, map_sub, map_div₀, map_pow, Complex.conj_ofReal, map_one,
      map_ofNat]
  · unfold bar value
    simp only
    rw [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
    have : t.rev = 1 ↔ t = 1 := by fin_cases t <;> decide
    simp only [this]

/-! ## Rounding -/

/-- Round a real number to an integer, towards zero. -/
noncomputable def tr (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

theorem tr_neg (x : ℝ) : tr (-x) = -tr x := by
  unfold tr
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]
  · subst h; simp
  · rw [if_neg (by linarith), if_pos h.le, neg_neg]

theorem tr_close (x : ℝ) : |(tr x : ℝ) - x| ≤ 1 := by
  unfold tr
  split_ifs with h
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · rw [abs_le]
    push_cast
    constructor <;> linarith [Int.floor_le (-x), Int.lt_floor_add_one (-x)]

/-- Round both coordinates to multiples of `1 / N`, towards zero. -/
noncomputable def rnd (N : ℕ) (z : ℂ) : ℂ :=
  ((tr (N * z.re) : ℂ) + (tr (N * z.im) : ℂ) * Complex.I) / N

theorem rnd_conj (N : ℕ) (z : ℂ) : rnd N (conj z) = conj (rnd N z) := by
  unfold rnd
  rw [Complex.conj_re, Complex.conj_im, mul_neg, tr_neg, map_div₀, map_add, map_mul,
    Complex.conj_I]
  simp only [map_intCast, map_natCast]
  push_cast
  ring

theorem rnd_close {N : ℕ} (hN : 0 < N) (z : ℂ) : ‖rnd N z - z‖ ≤ 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h₁ : rnd N z - z = ((((tr (N * z.re) : ℝ) - N * z.re : ℝ) : ℂ) +
      (((tr (N * z.im) : ℝ) - N * z.im : ℝ) : ℂ) * Complex.I) / N := by
    unfold rnd
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    push_cast
    field_simp
    ring
  rw [h₁, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ hN'.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [tr_close (N * z.re), tr_close (N * z.im)]

/-! ## Gaussian integers -/

/-- The ring of Gaussian integers inside `ℂ`. -/
def gaussInt : Subring ℂ where
  carrier := {z | ∃ x y : ℤ, z = x + y * Complex.I}
  mul_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨u, v, rfl⟩
    refine ⟨x * u - y * v, x * v + y * u, ?_⟩
    push_cast
    linear_combination ((y : ℂ) * v) * Complex.I_mul_I
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨u, v, rfl⟩
    exact ⟨x + u, y + v, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨-x, -y, by push_cast; ring⟩

theorem rnd_mem {N : ℕ} (hN : 0 < N) (z : ℂ) : (N : ℂ) * rnd N z ∈ gaussInt := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨tr (N * z.re), tr (N * z.im), ?_⟩
  unfold rnd
  rw [mul_div_cancel₀ _ hNc]

/-- A real Gaussian integer is an integer. -/
theorem int_of_gaussInt {z : ℂ} (hz : z ∈ gaussInt) (hc : conj z = z) : ∃ c : ℤ, z = c := by
  obtain ⟨x, y, rfl⟩ := hz
  have h₁ := Complex.conj_eq_iff_im.mp hc
  have h₂ : (y : ℝ) = 0 := by simpa using h₁
  have h₃ : y = 0 := by exact_mod_cast h₂
  exact ⟨x, by rw [h₃]; simp⟩

/-- All coefficients are Gaussian integers. -/
def GaussCoeffs (F : ℂ[X]) : Prop := F ∈ lifts gaussInt.subtype

theorem gaussCoeffs_iff {F : ℂ[X]} : GaussCoeffs F ↔ ∀ n, F.coeff n ∈ gaussInt := by
  unfold GaussCoeffs
  rw [lifts_iff_coeff_lifts]
  simp

/-! ## The numerator and the denominator -/

section Fraction
variable {m : ℕ} (E N : ℕ) (cc : Grid m → ℂ)

/-- `L_i = (E + 1) N - E N C_i z` -/
noncomputable def lin (i : Grid m) : ℂ[X] :=
  C ((E + 1 : ℂ) * N) - C ((E : ℂ) * (N * cc i)) * X

/-- `∑ w_i ∏_{j ≠ i} L_j` -/
noncomputable def comb (w : Grid m → ℂ) : ℂ[X] := ∑ i, C (w i) * ∏ j ∈ univ.erase i, lin E N cc j

/-- The denominator `V = ∏ L_i`. -/
noncomputable def denV : ℂ[X] := ∏ i, lin E N cc i

theorem lin_eval (i : Grid m) (z : ℂ) :
    (lin E N cc i).eval z = (E + 1 : ℂ) * N - (E : ℂ) * (N * cc i) * z := by
  simp [lin]

theorem comb_div {w : Grid m → ℂ} {z : ℂ} (hz : ∀ i, (lin E N cc i).eval z ≠ 0) :
    (comb E N cc w).eval z / (denV E N cc).eval z = ∑ i, w i / (lin E N cc i).eval z := by
  unfold comb denV
  rw [eval_finset_sum, eval_prod, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_prod, ← mul_prod_erase univ _ (mem_univ i)]
  have h₁ : ∏ j ∈ univ.erase i, (lin E N cc j).eval z ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hz j
  rw [mul_div_mul_right _ _ h₁]

/-! ### Coefficients -/

theorem lin_gauss (hc : ∀ i, (N : ℂ) * cc i ∈ gaussInt) (i : Grid m) :
    GaussCoeffs (lin E N cc i) := by
  have hE : (E : ℂ) ∈ gaussInt := natCast_mem _ _
  have hN : (N : ℂ) ∈ gaussInt := natCast_mem _ _
  rw [gaussCoeffs_iff]
  intro n
  unfold lin
  rw [coeff_sub, coeff_C, coeff_C_mul, coeff_X]
  refine gaussInt.sub_mem ?_ ?_
  · split_ifs
    · exact gaussInt.mul_mem (gaussInt.add_mem hE gaussInt.one_mem) hN
    · exact gaussInt.zero_mem
  · refine gaussInt.mul_mem (gaussInt.mul_mem hE (hc i)) ?_
    split_ifs
    · exact gaussInt.one_mem
    · exact gaussInt.zero_mem

theorem denV_gauss (hc : ∀ i, (N : ℂ) * cc i ∈ gaussInt) : GaussCoeffs (denV E N cc) :=
  Subsemiring.prod_mem _ fun i _ => lin_gauss E N cc hc i

theorem comb_gauss (hc : ∀ i, (N : ℂ) * cc i ∈ gaussInt) {w : Grid m → ℂ}
    (hw : ∀ i, w i ∈ gaussInt) : GaussCoeffs (comb E N cc w) := by
  refine Subsemiring.sum_mem _ fun i _ => Subsemiring.mul_mem _ ?_
    (Subsemiring.prod_mem _ fun j _ => lin_gauss E N cc hc j)
  exact C'_mem_lifts ⟨⟨w i, hw i⟩, rfl⟩

/-- Conjugate the coefficients. -/
noncomputable def cmap (F : ℂ[X]) : ℂ[X] := F.map (starRingEnd ℂ)

theorem lin_cmap (hc : ∀ i, cc (bar i) = conj (cc i)) (i : Grid m) :
    cmap (lin E N cc i) = lin E N cc (bar i) := by
  unfold cmap lin
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_C, map_X, hc]
  simp only [map_mul, map_add, map_natCast, map_one]

theorem denV_cmap (hc : ∀ i, cc (bar i) = conj (cc i)) : cmap (denV E N cc) = denV E N cc := by
  unfold denV
  rw [cmap, Polynomial.map_prod]
  calc ∏ i, (lin E N cc i).map (starRingEnd ℂ) = ∏ i, lin E N cc (barE m i) :=
        prod_congr rfl fun i _ => lin_cmap E N cc hc i
    _ = ∏ i, lin E N cc i := Equiv.prod_comp (barE m) _

theorem comb_cmap (hc : ∀ i, cc (bar i) = conj (cc i)) {w : Grid m → ℂ}
    (hw : ∀ i, w (bar i) = conj (w i)) : cmap (comb E N cc w) = comb E N cc w := by
  unfold comb
  rw [cmap, Polynomial.map_sum]
  have h₁ : ∀ i, (C (w i) * ∏ j ∈ univ.erase i, lin E N cc j).map (starRingEnd ℂ) =
      C (w (barE m i)) * ∏ j ∈ univ.erase (barE m i), lin E N cc j := by
    intro i
    rw [Polynomial.map_mul, map_C, Polynomial.map_prod]
    congr 1
    · exact congrArg C (hw i).symm
    · refine prod_equiv (barE m) (fun j => ?_) (fun j _ => lin_cmap E N cc hc j)
      simp
  simp_rw [h₁]
  exact Equiv.sum_comp (barE m) (fun i => C (w i) * ∏ j ∈ univ.erase i, lin E N cc j)

/-- Gaussian integer coefficients that are invariant under conjugation are integers. -/
theorem int_coeffs {F : ℂ[X]} (hF : GaussCoeffs F) (hc : cmap F = F) (n : ℕ) :
    ∃ c : ℤ, F.coeff n = c := by
  refine int_of_gaussInt (gaussCoeffs_iff.mp hF n) ?_
  conv_rhs => rw [← hc]
  rw [cmap, coeff_map]

/-! ### Size of the coefficients -/

theorem lin_l1 (hE : 1 ≤ E) {i : Grid m} (hc : ‖cc i‖ ≤ 2) :
    l1 (lin E N cc i) ≤ 4 * E * N := by
  have h₁ : lin E N cc i = C (-((E : ℂ) * (N * cc i))) * X + C ((E + 1 : ℂ) * N) := by
    unfold lin; rw [C_neg]; ring
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [h₁, l1_linear, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  have h₂ : ‖(E : ℂ) + 1‖ = E + 1 := by
    have := Complex.norm_natCast (E + 1); push_cast at this; exact this
  rw [h₂]
  have h₃ : (E : ℝ) * (N * ‖cc i‖) ≤ E * (N * 2) := by gcongr
  nlinarith

theorem denV_l1 (hE : 1 ≤ E) (hc : ∀ i, ‖cc i‖ ≤ 2) :
    l1 (denV E N cc) ≤ (4 * E * N) ^ (4 * m + 8) := by
  unfold denV
  refine (l1_prod_le _ _).trans ?_
  calc ∏ i, l1 (lin E N cc i) ≤ ∏ _i : Grid m, (4 * E * N : ℝ) :=
        prod_le_prod (fun _ _ => l1_nonneg _) fun i _ => lin_l1 E N cc hE (hc i)
    _ = (4 * E * N) ^ (4 * m + 8) := by rw [prod_const, card_univ, card_grid]

theorem comb_l1 (hE : 1 ≤ E) (hc : ∀ i, ‖cc i‖ ≤ 2) {w : Grid m → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 4 * E * N) :
    l1 (comb E N cc w) ≤ (4 * m + 8) * (4 * E * N) ^ (4 * m + 8) := by
  unfold comb
  refine (l1_sum_le _ _).trans ?_
  calc ∑ i, l1 (C (w i) * ∏ j ∈ univ.erase i, lin E N cc j)
      ≤ ∑ _i : Grid m, (4 * E * N : ℝ) ^ (4 * m + 8) := by
        refine sum_le_sum fun i _ => ?_
        rw [l1_C_mul]
        have h₁ : l1 (∏ j ∈ univ.erase i, lin E N cc j) ≤ (4 * E * N : ℝ) ^ (4 * m + 7) := by
          refine (l1_prod_le _ _).trans ?_
          calc ∏ j ∈ univ.erase i, l1 (lin E N cc j) ≤ ∏ _j ∈ univ.erase i, (4 * E * N : ℝ) :=
                prod_le_prod (fun _ _ => l1_nonneg _) fun j _ => lin_l1 E N cc hE (hc j)
            _ = (4 * E * N) ^ (4 * m + 7) := by
                rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, card_grid]; rfl
        calc ‖w i‖ * l1 (∏ j ∈ univ.erase i, lin E N cc j)
            ≤ (4 * E * N : ℝ) * (4 * E * N) ^ (4 * m + 7) :=
              mul_le_mul (hw i) h₁ (l1_nonneg _) (by positivity)
          _ = (4 * E * N) ^ (4 * m + 8) := by ring
    _ = (4 * m + 8) * (4 * E * N) ^ (4 * m + 8) := by
        rw [sum_const, card_univ, card_grid, nsmul_eq_mul]; push_cast; ring

/-! ### Degree and simple poles -/

variable {E N cc}

theorem lin_natDegree (hE : E ≠ 0) (hN : N ≠ 0) {i : Grid m} (hc : cc i ≠ 0) :
    (lin E N cc i).natDegree = 1 := by
  have h₁ : lin E N cc i = C (-((E : ℂ) * (N * cc i))) * X + C ((E + 1 : ℂ) * N) := by
    unfold lin; rw [C_neg]; ring
  rw [h₁, natDegree_linear]
  rw [neg_ne_zero]
  exact mul_ne_zero (by exact_mod_cast hE) (mul_ne_zero (by exact_mod_cast hN) hc)

theorem denV_natDegree (hE : E ≠ 0) (hN : N ≠ 0) (hc : ∀ i, cc i ≠ 0) :
    (denV E N cc).natDegree = 4 * m + 8 := by
  unfold denV
  rw [natDegree_prod _ _ fun i _ => ne_zero_of_natDegree_gt
    (by rw [lin_natDegree hE hN (hc i)]; norm_num : 0 < (lin E N cc i).natDegree)]
  simp_rw [lin_natDegree hE hN (hc _)]
  rw [sum_const, card_univ, card_grid, smul_eq_mul, mul_one]

theorem comb_natDegree (hE : E ≠ 0) (hN : N ≠ 0) (hc : ∀ i, cc i ≠ 0) (w : Grid m → ℂ) :
    (comb E N cc w).natDegree ≤ 4 * m + 7 := by
  unfold comb
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp_rw [lin_natDegree hE hN (hc _)]
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, card_grid, smul_eq_mul, mul_one]
  exact le_rfl

/-- The zero of `L_i`, that is, the pole of `G` next to the grid point `i`. -/
noncomputable def pole (E : ℕ) (cc : Grid m → ℂ) (i : Grid m) : ℂ := (E + 1 : ℂ) / (E * cc i)

theorem lin_eval_pole (hE : E ≠ 0) {i j : Grid m} (hc : cc i ≠ 0) :
    (lin E N cc j).eval (pole E cc i) = (E + 1 : ℂ) * N * (cc i - cc j) / cc i := by
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  rw [lin_eval, pole]
  field_simp

theorem comb_eval_pole (hE : E ≠ 0) (hN : N ≠ 0) (hc : ∀ i, cc i ≠ 0)
    (hinj : Function.Injective cc) {w : Grid m → ℂ} {i : Grid m} (hw : w i ≠ 0) :
    (comb E N cc w).eval (pole E cc i) ≠ 0 := by
  have hE1 : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero E
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h₁ : (comb E N cc w).eval (pole E cc i) =
      w i * ∏ j ∈ univ.erase i, (lin E N cc j).eval (pole E cc i) := by
    unfold comb
    rw [eval_finset_sum, sum_eq_single i]
    · rw [eval_mul, eval_C, eval_prod]
    · intro k _ hk
      rw [eval_mul, eval_prod]
      have : (lin E N cc i).eval (pole E cc i) = 0 := by
        rw [lin_eval_pole hE (hc i), sub_self, mul_zero, zero_div]
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk, mem_univ i⟩) this, mul_zero]
    · exact fun hh => absurd (mem_univ i) hh
  rw [h₁]
  refine mul_ne_zero hw (prod_ne_zero_iff.mpr fun j hj => ?_)
  rw [lin_eval_pole hE (hc i)]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero hE1 hN') (sub_ne_zero.mpr fun hh => ?_)) (hc i)
  exact (ne_of_mem_erase hj) (hinj hh).symm

/-- A polynomial that does not vanish at the zero of a linear factor is coprime to it. -/
theorem coprime_lin (hE : E ≠ 0) (hN : N ≠ 0) {i : Grid m} (hc : cc i ≠ 0) {F : ℂ[X]}
    (hF : F.eval (pole E cc i) ≠ 0) : IsCoprime F (lin E N cc i) := by
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := F) (a := pole E cc i)
  have hk : (E : ℂ) * (N * cc i) ≠ 0 := mul_ne_zero hE' (mul_ne_zero hN' hc)
  -- `L_i = -(E N C_i) (X - pole)`
  have h₁ : lin E N cc i = C (-((E : ℂ) * (N * cc i))) * (X - C (pole E cc i)) := by
    have h₂ : (E + 1 : ℂ) * N = (E : ℂ) * (N * cc i) * pole E cc i := by
      unfold pole; field_simp
    unfold lin
    rw [h₂, C_neg, C_mul]
    ring
  refine ⟨C (F.eval (pole E cc i))⁻¹, C (F.eval (pole E cc i))⁻¹ * S *
    C ((E : ℂ) * (N * cc i))⁻¹, ?_⟩
  have h₃ : C ((E : ℂ) * (N * cc i))⁻¹ * C (-((E : ℂ) * (N * cc i))) = (-1 : ℂ[X]) := by
    rw [← C_mul, mul_neg, inv_mul_cancel₀ hk]; simp
  have h₄ : C (F.eval (pole E cc i))⁻¹ * C (F.eval (pole E cc i)) = (1 : ℂ[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hF, C_1]
  rw [h₁]
  linear_combination C (F.eval (pole E cc i))⁻¹ * hS + h₄ +
    C (F.eval (pole E cc i))⁻¹ * S * (X - C (pole E cc i)) * h₃

theorem comb_coprime (hE : E ≠ 0) (hN : N ≠ 0) (hc : ∀ i, cc i ≠ 0)
    (hinj : Function.Injective cc) {w : Grid m → ℂ} (hw : ∀ i, w i ≠ 0) :
    IsCoprime (comb E N cc w) (denV E N cc) :=
  IsCoprime.prod_right fun i _ =>
    coprime_lin hE hN (hc i) (comb_eval_pole hE hN hc hinj (hw i))

theorem denV_derivative :
    derivative (denV E N cc) = comb E N cc fun i => -((E : ℂ) * (N * cc i)) := by
  have h₁ : derivative (∏ i, lin E N cc i) =
      ∑ i, (∏ j ∈ univ.erase i, lin E N cc j) * derivative (lin E N cc i) := derivative_prod
  unfold denV comb
  rw [h₁]
  refine sum_congr rfl fun i _ => ?_
  have : derivative (lin E N cc i) = C (-((E : ℂ) * (N * cc i))) := by
    unfold lin
    rw [derivative_sub, derivative_C, zero_sub, derivative_C_mul, derivative_X, mul_one, C_neg]
  rw [this, mul_comm]

/-- The denominator has only simple zeros: it is coprime to its derivative. -/
theorem denV_simple (hE : E ≠ 0) (hN : N ≠ 0) (hc : ∀ i, cc i ≠ 0)
    (hinj : Function.Injective cc) : IsCoprime (denV E N cc) (derivative (denV E N cc)) := by
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [denV_derivative]
  exact (comb_coprime hE hN hc hinj
    fun i => neg_ne_zero.mpr (mul_ne_zero hE' (mul_ne_zero hN' (hc i)))).symm

end Fraction

end HinfSimple
