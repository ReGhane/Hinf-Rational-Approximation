import HinfSimple.Target

/-!
# The explicit instance and the explicit approximation

* `numI m b`, `denI m b` are polynomials with integer coefficients, and `inst m b` is their
  quotient. This is the function `G` of the paper with an explicit rounding.
* `inst_eq`, `rounded_approx`: `inst m b` is `GG` for rounded data within `ε^20`.
* `model`: the function `ε² h_J` as a reduced fraction with rational coefficients and degree `m`.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

/-- All coefficients are rational. -/
def RatCoeffs (P : ℂ[X]) : Prop := ∀ k, ∃ x : ℚ, P.coeff k = (x : ℂ)

theorem RatCoeffs.of_map {P : ℂ[X]} (R : ℚ[X]) (hr : R.map (Rat.castHom ℂ) = P) :
    RatCoeffs P := by
  intro k
  exact ⟨R.coeff k, by rw [← hr, coeff_map]; rfl⟩

variable {κ : Type*} [Fintype κ]

/-! ## The approximation `ε² h_J` as a fraction -/

section Model
variable [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {J : Finset κ} (hJ' : J.card = m)
include h hJ'

/-- Lemma 6(a) for `ε² h_J`: rational coefficients, exact degree `m`, reduced and stable. -/
theorem model : ∃ P Q : ℂ[X], RatCoeffs P ∧ RatCoeffs Q ∧ P.natDegree = m ∧ Q.natDegree ≤ m ∧
    IsCoprime P Q ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z / Q.eval z = (eps m b : ℂ) ^ 2 * hJ b J z := by
  have hJc : Jᶜ.card = m := by rw [card_compl, h.card, hJ']; omega
  have hε : (eps m b : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast h.eps_pos.ne')
  have hb1 : ∀ k, (b k : ℂ) + 1 ≠ 0 := fun k => by exact_mod_cast Nat.succ_ne_zero (b k)
  set A : κ → ℂ[X] := fun k => C ((b k : ℂ) + 1) * X - C ((b k : ℂ) - 1) with hA
  set E : κ → ℂ[X] := fun k => C ((b k : ℂ) + 1) - C ((b k : ℂ) - 1) * X with hE
  have hAe : ∀ k z, (A k).eval z = ((b k : ℂ) + 1) * z - ((b k : ℂ) - 1) := fun k z => by simp [hA]
  have hEe : ∀ k z, (E k).eval z = ((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z := fun k z => by simp [hE]
  have hAd : ∀ k, (A k).natDegree = 1 := by
    intro k
    have : A k = C ((b k : ℂ) + 1) * X + C (-((b k : ℂ) - 1)) := by rw [hA, C_neg]; ring
    rw [this, natDegree_linear (hb1 k)]
  have hE0 : ∀ k z, ‖z‖ ≤ 1 → (E k).eval z ≠ 0 := by
    intro k z hz
    rw [hEe]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (den_ge (h.pos k) hz))
  refine ⟨C ((eps m b : ℂ) ^ 2) * ∏ k ∈ J, A k, ∏ k ∈ Jᶜ, E k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine RatCoeffs.of_map (C ((((MM m b : ℚ) ^ (9 * m))⁻¹) ^ 2) *
      ∏ k ∈ J, (C ((b k : ℚ) + 1) * X - C ((b k : ℚ) - 1))) ?_
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_X, eq_ratCast, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_pow, Rat.cast_inv, eps, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, hA]
  · refine RatCoeffs.of_map (∏ k ∈ Jᶜ, (C ((b k : ℚ) + 1) - C ((b k : ℚ) - 1) * X)) ?_
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_X, eq_ratCast, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one, hE]
  · rw [natDegree_C_mul hε, natDegree_prod _ _ fun k _ => ne_zero_of_natDegree_gt
      (by rw [hAd k]; norm_num : 0 < (A k).natDegree)]
    simp_rw [hAd]
    rw [sum_const, hJ', smul_eq_mul, mul_one]
  · refine (natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ Jᶜ, (E k).natDegree ≤ ∑ _k ∈ Jᶜ, 1 := by
          refine sum_le_sum fun k _ => (natDegree_sub_le _ _).trans ?_
          rw [natDegree_C]
          exact max_le (by norm_num) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = m := by rw [sum_const, hJc, smul_eq_mul, mul_one]
  · rw [isCoprime_mul_unit_left_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hε))]
    refine IsCoprime.prod_left fun k _ => IsCoprime.prod_right fun l _ => ?_
    -- `(b_l - 1) A_k + (b_k + 1) E_l = 2 (b_k + b_l)`
    have hs : (b k : ℂ) + b l ≠ 0 := by
      have h₁ := h.pos k
      exact_mod_cast (by omega : b k + b l ≠ 0)
    refine ⟨C (((b l : ℂ) - 1) / (2 * (b k + b l))), C (((b k : ℂ) + 1) / (2 * (b k + b l))), ?_⟩
    refine Polynomial.funext fun x => ?_
    rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, hAe, hEe, eval_one]
    field_simp
    ring
  · intro z hz
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun k _ => hE0 k z hz
  · intro z hz
    rw [eval_mul, eval_C, eval_prod, eval_prod, hJ_split]
    simp_rw [hAe, hEe]
    rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const, hJ', hJc]
    have h₁ : ∏ k ∈ Jᶜ, (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k _ => by rw [← hEe]; exact hE0 k z hz
    generalize ∏ k ∈ Jᶜ, (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z) = q at h₁ ⊢
    generalize ∏ k ∈ J, (((b k : ℂ) + 1) * z - ((b k : ℂ) - 1)) = p
    field_simp

end Model

/-! ## The rounded data -/

/-- `E = ε^(-8)` -/
def EE (m : ℕ) (b : κ → ℕ) : ℕ := MM m b ^ (72 * m)

/-- The common denominator `N = 2 ε^(-20)` of the rounded centers and weights. -/
def RN (m : ℕ) (b : κ → ℕ) : ℕ := 2 * MM m b ^ (180 * m)

/-- The rounded centers `C_i`. -/
noncomputable def cen (m : ℕ) (b : κ → ℕ) (i : Grid m) : ℂ :=
  rnd (RN m b) (conj (point m (eps m b) i))

/-- The rounded weights `D_i`. -/
noncomputable def wei (m : ℕ) (b : κ → ℕ) (i : Grid m) : ℂ := rnd (RN m b) (value m b i)

theorem cen_bar {m : ℕ} {b : κ → ℕ} (i : Grid m) : cen m b (bar i) = conj (cen m b i) := by
  unfold cen; rw [point_bar, ← rnd_conj]

theorem wei_bar {m : ℕ} {b : κ → ℕ} (i : Grid m) : wei m b (bar i) = conj (wei m b i) := by
  unfold wei; rw [value_bar, rnd_conj]

section Rounded
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b)
include h

theorem Adm.MM_pos : 0 < MM m b := by have := h.thirtytwo_le; omega

theorem Adm.RN_pos : 0 < RN m b := by have := h.MM_pos; unfold RN; positivity

theorem Adm.EE_pos : 0 < EE m b := by have := h.MM_pos; unfold EE; positivity

theorem two_div_RN : 2 / (RN m b : ℝ) = eps m b ^ 20 := by
  have : (0 : ℝ) < MM m b := by exact_mod_cast h.MM_pos
  unfold RN eps
  push_cast
  rw [inv_pow, ← pow_mul, show 9 * m * 20 = 180 * m by ring]
  field_simp

omit h in
theorem EE_eq : (EE m b : ℝ) = (eps m b ^ 8)⁻¹ := by
  unfold EE eps
  push_cast
  rw [inv_pow, inv_inv, ← pow_mul, show 9 * m * 8 = 72 * m by ring]

/-- The rounded data satisfy the requirements of the construction. -/
theorem rounded_approx : Approx m b (cen m b) (wei m b) where
  centers _ := (rnd_close h.RN_pos _).trans (two_div_RN h).le
  weights _ := (rnd_close h.RN_pos _).trans (two_div_RN h).le

theorem eps20 : eps m b ^ 20 ≤ eps m b ^ 2 / 1000 := by
  have hε := h.eps_pos
  have hε1 := h.eps_lt
  calc eps m b ^ 20 = eps m b ^ 2 * eps m b ^ 18 := by ring
    _ ≤ eps m b ^ 2 * eps m b ^ 1 := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
    _ ≤ eps m b ^ 2 * (1 / 1000) := by rw [pow_one]; gcongr
    _ = eps m b ^ 2 / 1000 := by ring

theorem eps2 : eps m b ^ 2 ≤ 1 / 1000 := by
  have hε := h.eps_pos
  have hε1 := h.eps_lt
  nlinarith

theorem cen_norm (i : Grid m) :
    1 - eps m b ^ 20 ≤ ‖cen m b i‖ ∧ ‖cen m b i‖ ≤ 1 + eps m b ^ 20 := by
  have h₁ := (rounded_approx h).centers i
  have h₂ : ‖conj (point m (eps m b) i)‖ = 1 := by rw [Complex.norm_conj, point_norm]
  have h₃ := abs_norm_sub_norm_le (cen m b i) (conj (point m (eps m b) i))
  rw [h₂] at h₃
  have h₄ := abs_le.mp (h₃.trans h₁)
  constructor <;> linarith [h₄.1, h₄.2]

theorem cen_norm_le (i : Grid m) : ‖cen m b i‖ ≤ 2 := by
  have h₁ := (cen_norm h i).2
  have h₂ := eps20 h
  have h₃ := eps2 h
  linarith

theorem cen_ne_zero (i : Grid m) : cen m b i ≠ 0 := by
  have h₁ := (cen_norm h i).1
  have h₂ := eps20 h
  have h₃ := eps2 h
  exact norm_pos_iff.mp (by linarith)

theorem cen_injective : Function.Injective (cen m b) := by
  intro i j hij
  by_contra hne
  have hε := h.eps_pos
  have hsep : (4 * (m : ℝ) + 2) * eps m b ^ 2 ≤ 1 / 4 := by
    have h₁ := h.eps_m
    have h₂ := h.eps_lt
    have h₃ := h.m_ge
    nlinarith
  have h₁ := point_sep hsep hne
  have h₂ := (rounded_approx h).centers i
  have h₃ := (rounded_approx h).centers j
  have h₄ : ‖point m (eps m b) i - point m (eps m b) j‖ =
      ‖conj (point m (eps m b) i) - conj (point m (eps m b) j)‖ := by
    rw [← map_sub, Complex.norm_conj]
  have h₅ : conj (point m (eps m b) i) - conj (point m (eps m b) j) =
      (cen m b j - conj (point m (eps m b) j)) - (cen m b i - conj (point m (eps m b) i)) := by
    rw [hij]; ring
  rw [h₄, h₅] at h₁
  have h₆ := norm_sub_le (cen m b j - conj (point m (eps m b) j))
    (cen m b i - conj (point m (eps m b) i))
  have h₇ := eps20 h
  have h₈ : 0 < eps m b ^ 2 := by positivity
  linarith

theorem half_le_value (i : Grid m) : 1 / 2 ≤ ‖value m b i‖ := by
  have hε := h.eps_pos
  have hε1 := h.eps_lt
  have hε2 := eps2 h
  have hε3 : eps m b ^ 3 ≤ 1 / 1000 := by
    calc eps m b ^ 3 ≤ eps m b ^ 2 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
      _ ≤ _ := hε2
  have h02 : 0 < eps m b ^ 2 := by positivity
  have h03 : 0 < eps m b ^ 3 := by positivity
  rcases i with j | ⟨s, t⟩
  · obtain ⟨s, hs, _, hv⟩ := value_root (b := b) j
    rw [hv, norm_mul, norm_div, Complex.norm_real, norm_norm,
      div_self (RR_norm_pos (root_norm m j) h).ne', mul_one]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h2 : ((1 - 2 * eps m b ^ 2) * s) ^ 2 = (1 - 2 * eps m b ^ 2) ^ 2 := by
      rw [mul_pow, hs2, mul_one]
    rw [h2]
    nlinarith
  · unfold value
    rw [norm_mul, norm_pow, sgn_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith

theorem wei_ne_zero (i : Grid m) : wei m b i ≠ 0 := by
  have h₁ := (rounded_approx h).weights i
  have h₂ := half_le_value h i
  have h₃ := norm_sub_norm_le (value m b i) (wei m b i)
  rw [norm_sub_rev] at h₃
  have h₄ := eps20 h
  have h₅ := eps2 h
  exact norm_pos_iff.mp (by linarith)

theorem wei_norm_le (i : Grid m) : ‖wei m b i‖ ≤ 3 := by
  have h₁ := (rounded_approx h).weights i
  have h₂ := value_norm_le h i
  have h₃ := norm_sub_norm_le (wei m b i) (value m b i)
  have h₄ := eps20 h
  have h₅ := eps2 h
  linarith

end Rounded

/-! ## The integer polynomials -/

/-- The numerator, with complex coefficients that turn out to be integers. -/
noncomputable def numC (m : ℕ) (b : κ → ℕ) : ℂ[X] :=
  comb (EE m b) (RN m b) (cen m b) fun i => (RN m b : ℂ) * wei m b i

/-- The denominator, with complex coefficients that turn out to be integers. -/
noncomputable def denC (m : ℕ) (b : κ → ℕ) : ℂ[X] := denV (EE m b) (RN m b) (cen m b)

/-- Read off integer coefficients. -/
noncomputable def toInt (F : ℂ[X]) : ℤ[X] :=
  ∑ n ∈ range (F.natDegree + 1), monomial n ⌊(F.coeff n).re⌋

theorem toInt_coeff {F : ℂ[X]} (hF : ∀ n, ∃ c : ℤ, F.coeff n = c) (n : ℕ) :
    ((toInt F).coeff n : ℂ) = F.coeff n := by
  unfold toInt
  rw [finset_sum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  obtain ⟨c, hc⟩ := hF n
  split_ifs with hn
  · rw [hc]; simp
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)]; simp

theorem map_toInt {F : ℂ[X]} (hF : ∀ n, ∃ c : ℤ, F.coeff n = c) :
    (toInt F).map (Int.castRingHom ℂ) = F := by
  ext n
  rw [coeff_map]
  exact toInt_coeff hF n

/-- The numerator of the instance. -/
noncomputable def numI (m : ℕ) (b : κ → ℕ) : ℤ[X] := toInt (numC m b)

/-- The denominator of the instance. -/
noncomputable def denI (m : ℕ) (b : κ → ℕ) : ℤ[X] := toInt (denC m b)

/-- The value of a polynomial with integer coefficients at a complex number. -/
noncomputable def evalC (F : ℤ[X]) (z : ℂ) : ℂ := (F.map (Int.castRingHom ℂ)).eval z

/-- The instance: the quotient of two polynomials with integer coefficients. -/
noncomputable def inst (m : ℕ) (b : κ → ℕ) (z : ℂ) : ℂ := evalC (numI m b) z / evalC (denI m b) z

section Inst
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b)
include h

theorem numC_int (n : ℕ) : ∃ c : ℤ, (numC m b).coeff n = c := by
  refine int_coeffs ?_ ?_ n
  · exact comb_gauss _ _ _ (fun _ => rnd_mem h.RN_pos _) (fun _ => rnd_mem h.RN_pos _)
  · refine comb_cmap _ _ _ cen_bar fun i => ?_
    rw [wei_bar, map_mul, map_natCast]

theorem denC_int (n : ℕ) : ∃ c : ℤ, (denC m b).coeff n = c :=
  int_coeffs (denV_gauss _ _ _ fun _ => rnd_mem h.RN_pos _) (denV_cmap _ _ _ cen_bar) n

theorem numI_map : (numI m b).map (Int.castRingHom ℂ) = numC m b := map_toInt (numC_int h)

theorem denI_map : (denI m b).map (Int.castRingHom ℂ) = denC m b := map_toInt (denC_int h)

/-- `L_i` has no zero in the closed unit disk. -/
theorem lin_ne_zero (i : Grid m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (lin (EE m b) (RN m b) (cen m b) i).eval z ≠ 0 := by
  have hN : (0 : ℝ) < RN m b := by exact_mod_cast h.RN_pos
  have hE : (0 : ℝ) < EE m b := by exact_mod_cast h.EE_pos
  have hε := h.eps_pos
  have hε1 := h.eps_lt
  rw [lin_eval]
  intro h0
  have h₁ : ((EE m b : ℂ) + 1) * RN m b = (EE m b : ℂ) * (RN m b * cen m b i) * z :=
    sub_eq_zero.mp h0
  have h₂ := congrArg norm h₁
  have h₃ : ‖(EE m b : ℂ) + 1‖ = EE m b + 1 := norm_cast_add_one _
  rw [norm_mul, h₃, Complex.norm_natCast, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast] at h₂
  have h₄ := (cen_norm h i).2
  -- `E ε^20 < 1`
  have h₅ : (EE m b : ℝ) * eps m b ^ 20 < 1 := by
    rw [EE_eq]
    have h6 : (eps m b ^ 8)⁻¹ * eps m b ^ 20 = eps m b ^ 12 := by field_simp
    rw [h6]
    exact pow_lt_one₀ hε.le (by linarith) (by norm_num)
  have h₆ : (EE m b : ℝ) * (RN m b * ‖cen m b i‖) * ‖z‖ ≤
      EE m b * (RN m b * (1 + eps m b ^ 20)) * 1 := by gcongr
  nlinarith

theorem denC_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : (denC m b).eval z ≠ 0 := by
  unfold denC denV
  rw [eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => lin_ne_zero h i hz

/-- The instance is the function `G` for the rounded centers and weights. -/
theorem inst_eq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    inst m b z = GG (eps m b) (cen m b) (wei m b) z := by
  have hN : (RN m b : ℂ) ≠ 0 := by exact_mod_cast h.RN_pos.ne'
  have hE : (EE m b : ℂ) ≠ 0 := by exact_mod_cast h.EE_pos.ne'
  have hε : (eps m b : ℂ) ≠ 0 := by exact_mod_cast h.eps_pos.ne'
  have hEε : (eps m b : ℂ) ^ 8 = (EE m b : ℂ)⁻¹ := by
    have h₁ : (EE m b : ℂ) = ((eps m b : ℂ) ^ 8)⁻¹ := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (EE_eq)
    rw [h₁, inv_inv]
  unfold inst evalC
  rw [numI_map h, denI_map h, numC, denC, comb_div _ _ _ fun i => lin_ne_zero h i hz]
  unfold GG
  refine sum_congr rfl fun i _ => ?_
  have h₁ := lin_ne_zero h i hz
  rw [lin_eval] at h₁ ⊢
  have h₂ : 1 + (eps m b : ℂ) ^ 8 - cen m b i * z =
      (((EE m b : ℂ) + 1) * RN m b - EE m b * (RN m b * cen m b i) * z) / (EE m b * RN m b) := by
    rw [hEε]; field_simp
  rw [h₂, hEε]
  field_simp

end Inst

end HinfSimple
