import HinfSimple.Forward

/-!
# Step 4: a good approximation gives a split

* `LL m b P Q` is the polynomial `L` of equation (11).
* `forced_root` and `forced_real` are the two parts of Lemma 8.
* `Fit.L_small` is Lemma 9, `Fit.exists_J` is Lemma 10, `Fit.PQ_ends` is Lemma 11, and
  `Fit.H_ends` is Lemma 12.
* `reverse` is Proposition 13. It does not use that the approximation is stable, only that it
  has no poles on the unit circle.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

variable {κ : Type*} [Fintype κ]

/-! ## The polynomial `L` -/

/-- The polynomial `L` of equation (11). -/
noncomputable def LL (m : ℕ) (b : κ → ℕ) (P Q : ℂ[X]) : ℂ[X] :=
  P * star m Q * ∏ k, (1 - C (rr b k : ℂ) * X) - star m P * Q * ∏ k, (X - C (rr b k : ℂ))

theorem LL_natDegree {m : ℕ} {b : κ → ℕ} (h : Adm m b) {P Q : ℂ[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ m) : (LL m b P Q).natDegree ≤ 4 * m := by
  have h₁ : (∏ k, (1 - C (rr b k : ℂ) * X) : ℂ[X]).natDegree ≤ 2 * m := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ k, (1 - C (rr b k : ℂ) * X : ℂ[X]).natDegree ≤ ∑ _k : κ, 1 := by
          refine sum_le_sum fun k _ => (natDegree_sub_le _ _).trans ?_
          rw [natDegree_one]
          exact max_le (by norm_num) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = 2 * m := by simp [h.card]
  have h₂ : (∏ k, (X - C (rr b k : ℂ)) : ℂ[X]).natDegree ≤ 2 * m := by
    refine (natDegree_prod_le _ _).trans ?_
    simp [h.card]
  have h₃ := star_natDegree m Q
  have h₄ := star_natDegree m P
  unfold LL
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := natDegree_mul_le (p := P) (q := star m Q)
    omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_mul_le (p := star m P) (q := Q)
    omega

/-- Equation (12): `L(z) = 2 i z^(2m) Im (P conj (Q R))` on the unit circle. -/
theorem LL_circle {m : ℕ} {b : κ → ℕ} (h : Adm m b) {P Q : ℂ[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    (LL m b P Q).eval z = 2 * Complex.I * z ^ (2 * m) *
      ((P.eval z * conj (Q.eval z * RR m b z)).im : ℂ) := by
  have hz0 : z ^ m ≠ 0 := pow_ne_zero m (norm_ne_zero_iff.mp (by rw [hz]; norm_num))
  have h₁ : ∏ k, (1 - (rr b k : ℂ) * z) = z ^ m * conj (RR m b z) := by
    rw [conj_RR hz h.card, mul_inv_cancel_left₀ hz0]
  have h₂ : ∏ k, (z - (rr b k : ℂ)) = z ^ m * RR m b z := by
    unfold RR; rw [mul_inv_cancel_left₀ hz0]
  unfold LL
  rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_mul, eval_prod, eval_prod]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [h₁, h₂, star_eval_circle hQ hz, star_eval_circle hP hz]
  have h₃ := Complex.sub_conj (P.eval z * conj (Q.eval z * RR m b z))
  have h₄ : P.eval z * (z ^ m * conj (Q.eval z)) * (z ^ m * conj (RR m b z)) -
      z ^ m * conj (P.eval z) * Q.eval z * (z ^ m * RR m b z) =
      z ^ (2 * m) * (P.eval z * conj (Q.eval z * RR m b z) -
        conj (P.eval z * conj (Q.eval z * RR m b z))) := by
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [h₄, h₃]
  push_cast
  ring

/-- Equation (14): the numbers `z L(z)` add up to zero over the solutions of `z^(4m+2) = -1`. -/
theorem sum_root_mul_eval {m : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ 4 * m) :
    ∑ j, root m j * F.eval (root m j) = 0 := by
  calc ∑ j, root m j * F.eval (root m j)
      = ∑ j, ∑ l ∈ range (4 * m + 1), F.coeff l * root m j ^ (l + 1) := by
        refine sum_congr rfl fun j _ => ?_
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hF), mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ = ∑ l ∈ range (4 * m + 1), F.coeff l * ∑ j, root m j ^ (l + 1) := by
        rw [sum_comm]
        exact sum_congr rfl fun l _ => by rw [mul_sum]
    _ = 0 := by
        refine sum_eq_zero fun l hl => ?_
        have := mem_range.mp hl
        rw [root_sum (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega), mul_zero]

/-- Real numbers that add up to zero and are at most `c` are at least `-(n - 1) c`. -/
theorem abs_le_of_sum_zero {n : ℕ} {x : Fin (n + 2) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∑ j, x j = 0)
    (h : ∀ j, x j ≤ c) (j : Fin (n + 2)) : |x j| ≤ (n + 1) * c := by
  have h₁ : x j + ∑ i ∈ univ.erase j, x i = 0 := by rw [add_sum_erase univ x (mem_univ j), h0]
  have h₂ : ∑ i ∈ univ.erase j, x i ≤ (n + 1) * c := by
    refine (sum_le_sum fun i _ => h i).trans ?_
    rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by norm_num)
  have h₃ := h j
  have h₄ : c ≤ (n + 1) * c := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-! ## Lemma 8: what the error bound implies -/

/-- Lemma 8(a), as a statement about complex numbers: `g` is the prescribed value,
`u = R / |R|`, `G` is the value of `G` and `H` is the value of the approximation. -/
theorem forced_root {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {g G H u : ℂ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hu : ‖u‖ = 1)
    (hg : g = (((2 * ε : ℝ) : ℂ) + (((1 - 2 * ε ^ 2) * s : ℝ) : ℂ) * Complex.I) * u)
    (hG : ‖G - g‖ ≤ ε ^ 5) (hH : ‖G - H‖ ≤ 1) :
    -(3 * ε * ‖H‖) ≤ s * (H * conj u).im := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hε4 : 0 < ε ^ 4 := by positivity
  have hε5 : ε ^ 5 ≤ ε ^ 4 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
  have hε41 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  -- `|g|² = 1 + 4 ε⁴`
  have h₁ : ‖g‖ ^ 2 = 1 + 4 * ε ^ 4 := by
    have h2 : ((1 - 2 * ε ^ 2) * s) ^ 2 = (1 - 2 * ε ^ 2) ^ 2 := by rw [mul_pow, hs2, mul_one]
    rw [hg, norm_mul, hu, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, h2]
    ring
  have h₂ : 1 + ε ^ 4 ≤ ‖g‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h₁]
    nlinarith
  have h₃ : 1 ≤ ‖G‖ := by
    have := norm_sub_norm_le g G
    rw [norm_sub_rev] at this
    linarith
  -- one value of `G` imposes one inequality
  have h₄ : 0 ≤ (G * conj H).re := by
    have h5 := Complex.normSq_sub G H
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h5
    have h6 : ‖G - H‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hH
    have h7 : 1 ≤ ‖G‖ ^ 2 := one_le_pow₀ h₃
    nlinarith [sq_nonneg ‖H‖]
  have h₅ : -(ε ^ 5 * ‖H‖) ≤ (g * conj H).re := by
    have h6 : (g * conj H).re = (G * conj H).re - ((G - g) * conj H).re := by
      rw [← Complex.sub_re]; congr 1; ring
    have h7 := Complex.abs_re_le_norm ((G - g) * conj H)
    rw [norm_mul, Complex.norm_conj] at h7
    have h8 : ‖G - g‖ * ‖H‖ ≤ ε ^ 5 * ‖H‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    have h9 := (abs_le.mp h7).2
    linarith
  -- write `H conj u = x + i y`
  set T := H * conj u with hT
  have h₆ : (g * conj H).re = 2 * ε * T.re + (1 - 2 * ε ^ 2) * (s * T.im) := by
    have h7 : g * conj H =
        (((2 * ε : ℝ) : ℂ) + (((1 - 2 * ε ^ 2) * s : ℝ) : ℂ) * Complex.I) * conj T := by
      rw [hg, hT, map_mul, Complex.conj_conj]; ring
    rw [h7, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have h₇ : ‖T‖ = ‖H‖ := by rw [hT, norm_mul, Complex.norm_conj, hu, mul_one]
  have h₈ : T.re ≤ ‖H‖ := by rw [← h₇]; exact (le_abs_self _).trans (Complex.abs_re_le_norm T)
  have h₉ : 0 ≤ ‖H‖ := norm_nonneg _
  rw [h₆] at h₅
  by_contra hcon
  push_neg at hcon
  have h10 : 0 < 1 - 2 * ε ^ 2 := by nlinarith
  have h11 : (1 - 2 * ε ^ 2) * (s * T.im) < (1 - 2 * ε ^ 2) * -(3 * ε * ‖H‖) :=
    mul_lt_mul_of_pos_left hcon h10
  have h12 : 2 * ε * T.re ≤ 2 * ε * ‖H‖ := by gcongr
  -- `2ε + ε⁵ ≤ 3ε (1 - 2ε²)`
  have h13 : 2 * ε + ε ^ 5 ≤ 3 * ε * (1 - 2 * ε ^ 2) := by
    have h14 : ε ^ 4 ≤ 1 / 10 := by
      calc ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
        _ ≤ 1 / 10 := by linarith
    have h15 : ε ^ 2 ≤ 1 / 1000 := by nlinarith
    nlinarith
  have h16 := mul_le_mul_of_nonneg_right h13 h₉
  nlinarith

section Real
variable {G H g σ : ℂ} {a δ : ℝ} (hσ : ‖σ‖ = 1) (hσ2 : σ * σ = 1) (hg : g = σ * (a : ℂ))
  (hG : ‖G - g‖ ≤ δ) (hH : ‖G - H‖ ≤ 1)
include hσ hσ2 hg hG hH

/-- Lemma 8(b), as a statement about complex numbers. -/
theorem forced_real : a - 1 - δ ≤ (σ * H).re ∧ (σ * H).re ≤ a + 1 + δ := by
  have h₁ : σ * H = (a : ℂ) + σ * (G - g) - σ * (G - H) := by
    rw [hg]; linear_combination (a : ℂ) * hσ2
  have h₂ := Complex.abs_re_le_norm (σ * (G - g))
  have h₃ := Complex.abs_re_le_norm (σ * (G - H))
  rw [norm_mul, hσ, one_mul] at h₂ h₃
  have h₄ := abs_le.mp (h₂.trans hG)
  have h₅ := abs_le.mp (h₃.trans hH)
  rw [h₁, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  constructor <;> linarith [h₄.1, h₄.2, h₅.1, h₅.2]

end Real

/-! ## The normalized approximation -/

/-- The standing assumptions of the formal proof: `H = lam P / Q` as in equation (15), with
`lam > 0` and `‖P‖₁ = ‖Q‖₁ = 1`, has degree at most `m`, no poles on the unit circle, and error
at most one. -/
structure Fit (m : ℕ) (b : κ → ℕ) (cc dd : Grid m → ℂ) (lam : ℝ) (P Q : ℂ[X]) : Prop where
  degP : P.natDegree ≤ m
  degQ : Q.natDegree ≤ m
  lam_pos : 0 < lam
  l1P : l1 P = 1
  l1Q : l1 Q = 1
  den : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0
  fit : ∀ z : ℂ, ‖z‖ = 1 → ‖GG (eps m b) cc dd z - lam * (P.eval z / Q.eval z)‖ ≤ 1

section FitLemmas
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ} (hCD : Approx m b cc dd)
  {lam : ℝ} {P Q : ℂ[X]} (hF : Fit m b cc dd lam P Q)

include h hF in
/-- `H conj (R / |R|)` is a positive multiple of `P conj (Q R)`. -/
theorem Fit.scaled {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ (lam * (P.eval z / Q.eval z)) * conj (RR m b z / (‖RR m b z‖ : ℂ)) =
      c * (P.eval z * conj (Q.eval z * RR m b z)) := by
  have hR := RR_norm_pos hz h
  have hQ := hF.den z hz
  have hQn : 0 < ‖Q.eval z‖ := norm_pos_iff.mpr hQ
  have hR' : (‖RR m b z‖ : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hQc : conj (Q.eval z) ≠ 0 := by rwa [Ne, map_eq_zero]
  have hQQ : (‖Q.eval z‖ : ℂ) ^ 2 = Q.eval z * conj (Q.eval z) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  refine ⟨lam / (‖Q.eval z‖ ^ 2 * ‖RR m b z‖), by have := hF.lam_pos; positivity, ?_⟩
  rw [map_div₀, Complex.conj_ofReal, map_mul]
  push_cast
  rw [hQQ]
  field_simp

include h hCD hF in
/-- The numbers `z L(z)` at the solutions of `z^(4m+2) = -1` are real and almost nonpositive. -/
theorem Fit.root_ineq (j : Fin (4 * m + 2)) :
    ∃ x : ℝ, root m j * (LL m b P Q).eval (root m j) = x ∧ x ≤ 6 * 4 ^ m * eps m b := by
  classical
  have hp := root_norm m j
  have hR := RR_norm_pos hp h
  obtain ⟨s, hs, hs2, hv⟩ := value_root (b := b) j
  have hu : ‖RR m b (root m j) / (‖RR m b (root m j)‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hR.ne']
  have hG := G_at h hCD (.inl j)
  change ‖GG (eps m b) cc dd (root m j) - _‖ ≤ _ at hG
  have h₁ := forced_root h.eps_pos h.eps_lt hs hu hv hG (hF.fit _ hp)
  obtain ⟨c, hc, h₂⟩ := hF.scaled h hp
  set A := P.eval (root m j) * conj (Q.eval (root m j) * RR m b (root m j)) with hA
  have h₃ : ‖(lam : ℂ) * (P.eval (root m j) / Q.eval (root m j))‖ = c * ‖A‖ := by
    have : ‖(lam : ℂ) * (P.eval (root m j) / Q.eval (root m j)) *
        conj (RR m b (root m j) / (‖RR m b (root m j)‖ : ℂ))‖ = ‖(c : ℂ) * A‖ := by rw [h₂]
    rw [norm_mul, Complex.norm_conj, hu, mul_one, norm_mul (c : ℂ) A, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc] at this
    exact this
  rw [h₂, h₃, Complex.im_ofReal_mul] at h₁
  have h₄ : -(3 * eps m b * ‖A‖) ≤ s * A.im := by
    have : c * -(3 * eps m b * ‖A‖) ≤ c * (s * A.im) := by linarith
    exact le_of_mul_le_mul_left this hc
  have h₅ : ‖A‖ ≤ 4 ^ m := by
    rw [hA, norm_mul, Complex.norm_conj, norm_mul]
    have h6 := norm_eval_le P hp.le
    have h7 := norm_eval_le Q hp.le
    rw [hF.l1P] at h6
    rw [hF.l1Q] at h7
    have h8 := RR_norm_le hp h
    calc ‖P.eval (root m j)‖ * (‖Q.eval (root m j)‖ * ‖RR m b (root m j)‖)
        ≤ 1 * (1 * 4 ^ m) :=
          mul_le_mul h6 (mul_le_mul h7 h8 (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = 4 ^ m := by ring
  refine ⟨-(2 * (s * A.im)), ?_, ?_⟩
  · rw [LL_circle h hF.degP hF.degQ hp, ← hA]
    have h₆ : root m j * (2 * Complex.I * root m j ^ (2 * m) * (A.im : ℂ)) =
        2 * Complex.I * root m j ^ (2 * m + 1) * (A.im : ℂ) := by ring
    rw [h₆, hs2]
    push_cast
    linear_combination (2 * (s : ℂ) * (A.im : ℂ)) * Complex.I_mul_I
  · have h₆ : 3 * eps m b * ‖A‖ ≤ 3 * eps m b * 4 ^ m := by
      have := h.eps_pos; gcongr
    linarith

include h hCD hF in
/-- Lemma 9: the coefficients of `L` are tiny. -/
theorem Fit.L_small : l1 (LL m b P Q) ≤ yy m b ^ 7 := by
  have hdeg := LL_natDegree h hF.degP hF.degQ
  choose x hx hx' using fun j => hF.root_ineq h hCD j
  have h0 : ∑ j, x j = 0 := by
    have h₁ := sum_root_mul_eval hdeg
    simp_rw [hx] at h₁
    exact_mod_cast h₁
  set c := 6 * 4 ^ m * eps m b with hc
  have hc0 : 0 ≤ c := by have := h.eps_pos; positivity
  have h₁ : ∀ j, ‖(LL m b P Q).eval (root m j)‖ ≤ (4 * m + 1) * c := by
    intro j
    have h₂ := abs_le_of_sum_zero (n := 4 * m) hc0 h0 hx' j
    have h₃ : ‖(LL m b P Q).eval (root m j)‖ = |x j| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hx, norm_mul, root_norm, one_mul]
    rw [h₃]
    push_cast at h₂
    exact h₂
  have h₂ := fun i => norm_coeff_le_of_root (F := LL m b P Q) (by omega) h₁ i
  rw [l1_eq_range (Nat.lt_succ_of_le hdeg)]
  calc ∑ i ∈ range (4 * m + 1), ‖(LL m b P Q).coeff i‖
      ≤ ∑ _i ∈ range (4 * m + 1), (4 * (m : ℝ) + 1) * c := sum_le_sum fun i _ => h₂ i
    _ = 6 * (4 * (m : ℝ) + 1) ^ 2 * 4 ^ m * yy m b ^ 2 * yy m b ^ 7 := by
        rw [sum_const, card_range, nsmul_eq_mul, hc, eps_eq]; push_cast; ring
    _ ≤ 1 * yy m b ^ 7 :=
        mul_le_mul_of_nonneg_right h.average_yy (pow_nonneg h.yy_pos.le 7)
    _ = yy m b ^ 7 := one_mul _

end FitLemmas

/-! ## Lemma 10: each `r_k` gives a zero or a pole -/

theorem Adm.dvd_B {b : κ → ℕ} (k : κ) : b k ∣ BB b := dvd_prod_of_mem b (mem_univ k)

theorem Adm.B_pos {m : ℕ} {b : κ → ℕ} (h : Adm m b) : 0 < BB b := by have := h.four_le; omega

theorem Adm.le_B {m : ℕ} {b : κ → ℕ} (h : Adm m b) (k : κ) : (b k : ℝ) ≤ BB b := by
  exact_mod_cast Nat.le_of_dvd h.B_pos (Adm.dvd_B k)

theorem Adm.mul_le_B [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {k l : κ} (hkl : k ≠ l) :
    (b k : ℝ) * b l ≤ BB b := by
  have h₁ : b k * b l ∣ BB b := by
    rw [← prod_pair hkl]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  exact_mod_cast Nat.le_of_dvd h.B_pos h₁

/-- `∏_l (1 - r_l r_k) ≥ 1 / B` -/
theorem prod_one_sub_ge {m : ℕ} {b : κ → ℕ} (h : Adm m b) (k : κ) :
    1 / (BB b : ℝ) ≤ ‖∏ l, (1 - (rr b l : ℂ) * (rr b k : ℂ))‖ := by
  have hb : ∀ l, 1 ≤ b l := fun l => (by norm_num : 1 ≤ 2).trans (h.two_le l)
  rw [norm_prod, BB, Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_le_prod (fun _ _ => by positivity) fun l _ => ?_
  have h₁ : (1 - (rr b l : ℂ) * (rr b k : ℂ)) = ((1 - rr b l * rr b k : ℝ) : ℂ) := by push_cast; ring
  have h₂ := rr_nonneg (hb l)
  have h₃ := rr_lt_one (hb l)
  have h₄ := rr_nonneg (hb k)
  have h₅ := rr_lt_one (hb k)
  have h₆ := inv_le_one_sub_rr (hb l)
  have h₇ : rr b l * rr b k ≤ rr b l := mul_le_of_le_one_right h₂ h₅.le
  rw [h₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← one_div]
  linarith

/-- The interpolation nodes: `1` and the numbers `r_k`. -/
noncomputable def node (b : κ → ℕ) : Option κ → ℂ
  | none => 1
  | some k => (rr b k : ℂ)

section Nodes
variable [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b)
include h

omit [DecidableEq κ] in
theorem node_norm_le (o : Option κ) : ‖node b o‖ ≤ 1 := by
  cases o with
  | none => simp [node]
  | some k => exact rr_norm_le ((by norm_num : 1 ≤ 2).trans (h.two_le k))

theorem node_sep {o o' : Option κ} (hne : o ≠ o') : 1 / (BB b : ℝ) ≤ ‖node b o - node b o'‖ := by
  have hB : (0 : ℝ) < BB b := by exact_mod_cast h.B_pos
  have hb : ∀ l, 1 ≤ b l := fun l => (by norm_num : 1 ≤ 2).trans (h.two_le l)
  have h₁ : ∀ k, 1 / (BB b : ℝ) ≤ ‖(1 : ℂ) - (rr b k : ℂ)‖ := by
    intro k
    have hk : (0 : ℝ) < b k := by exact_mod_cast (hb k)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [rr_lt_one (hb k)])]
    exact (one_div_le_one_div_of_le hk (h.le_B k)).trans (inv_le_one_sub_rr (hb k))
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hne
    | some l => exact h₁ l
  | some k =>
    cases o' with
    | none => rw [norm_sub_rev]; exact h₁ k
    | some l =>
      have hkl : k ≠ l := fun hh => hne (by rw [hh])
      have hk : (0 : ℝ) < b k := by exact_mod_cast (hb k)
      have hl : (0 : ℝ) < b l := by exact_mod_cast (hb l)
      change _ ≤ ‖(rr b k : ℂ) - (rr b l : ℂ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (rr_dist (h.two_le k) (h.two_le l) (fun hh => hkl (h.inj hh)))
      exact one_div_le_one_div_of_le (by positivity) (h.mul_le_B hkl)

/-- Equation (16): a polynomial of degree at most `m` that is at most `M^(-3m)` at `m + 1` of
the nodes has coefficient norm at most `M^(-2m)`. -/
theorem small_l1 {F : ℂ[X]} (hF : F.natDegree ≤ m) (s : Finset (Option κ)) (hs : s.card = m + 1)
    (hτ : ∀ o ∈ s, ‖F.eval (node b o)‖ ≤ yy m b ^ 3) : l1 F ≤ yy m b ^ 2 := by
  have hB : (0 : ℝ) < BB b := by exact_mod_cast h.B_pos
  have h₁ := l1_le_of_small hF s hs (node b) hB (fun o _ => node_norm_le h o)
    (fun o _ o' _ hne => node_sep h hne) hτ
  refine h₁.trans ?_
  calc ((m : ℝ) + 1) * (2 * BB b) ^ m * yy m b ^ 3
      = ((m : ℝ) + 1) * (2 * BB b) ^ m * yy m b * yy m b ^ 2 := by ring
    _ ≤ 1 * yy m b ^ 2 := mul_le_mul_of_nonneg_right h.interp_yy (sq_nonneg _)
    _ = yy m b ^ 2 := one_mul _

omit [DecidableEq κ] in
theorem Adm.delta_lt : yy m b ^ 2 ≤ 1 / 1000 := by
  have := h.yy_pos
  have := h.yy_le
  nlinarith

/-- A normalized polynomial of degree at most `m` is small at no more than `m` of the `r_k`. -/
theorem card_le_of_small {F : ℂ[X]} (hF : F.natDegree ≤ m) (hF1 : l1 F = 1) (J : Finset κ)
    (hJ : ∀ k ∈ J, ‖F.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3) : J.card ≤ m := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨S, hSJ, hS⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hcon)
  have h₁ := small_l1 h hF (S.map Function.Embedding.some) (by rw [card_map, hS]) (by
    intro o ho
    obtain ⟨k, hk, rfl⟩ := mem_map.mp ho
    exact hJ k (hSJ hk))
  have := h.delta_lt
  linarith

end Nodes

section Decode
variable [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ}
  (hCD : Approx m b cc dd) {lam : ℝ} {P Q : ℂ[X]} (hF : Fit m b cc dd lam P Q)
include h hCD hF

omit [DecidableEq κ] in
theorem Fit.prod_le (k : κ) :
    ‖P.eval (rr b k : ℂ)‖ * ‖(star m Q).eval (rr b k : ℂ)‖ ≤ yy m b ^ 6 := by
  have hB : (0 : ℝ) < BB b := by exact_mod_cast h.B_pos
  have hb : 1 ≤ b k := (by norm_num : 1 ≤ 2).trans (h.two_le k)
  have h₁ : (LL m b P Q).eval (rr b k : ℂ) = P.eval (rr b k : ℂ) * (star m Q).eval (rr b k : ℂ) *
      ∏ l, (1 - (rr b l : ℂ) * (rr b k : ℂ)) := by
    unfold LL
    rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_mul, eval_prod, eval_prod]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [prod_eq_zero (f := fun l => (rr b k : ℂ) - (rr b l : ℂ)) (mem_univ k) (sub_self _), mul_zero,
      sub_zero]
  have h₂ := (norm_eval_le (LL m b P Q) (rr_norm_le hb)).trans (hF.L_small h hCD)
  rw [h₁, norm_mul, norm_mul] at h₂
  have h₃ := prod_one_sub_ge h k
  have h₄ : 0 ≤ ‖P.eval (rr b k : ℂ)‖ * ‖(star m Q).eval (rr b k : ℂ)‖ := by positivity
  have h₅ : ‖P.eval (rr b k : ℂ)‖ * ‖(star m Q).eval (rr b k : ℂ)‖ * (1 / (BB b : ℝ)) ≤
      yy m b ^ 7 := (mul_le_mul_of_nonneg_left h₃ h₄).trans h₂
  rw [mul_one_div, div_le_iff₀ hB] at h₅
  refine h₅.trans ?_
  have h₆ := h.B_yy
  have h₇ := pow_nonneg h.yy_pos.le 6
  calc yy m b ^ 7 * (BB b : ℝ) = yy m b ^ 6 * ((BB b : ℝ) * yy m b) := by ring
    _ ≤ yy m b ^ 6 * 1 := mul_le_mul_of_nonneg_left (by linarith) h₇
    _ = yy m b ^ 6 := mul_one _

/-- Lemma 10. -/
theorem Fit.exists_J : ∃ J : Finset κ, J.card = m ∧
    (∀ k ∈ J, ‖P.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3) ∧
    (∀ k ∈ Jᶜ, ‖(star m Q).eval (rr b k : ℂ)‖ ≤ yy m b ^ 3) := by
  classical
  set J : Finset κ := univ.filter fun k => ‖P.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3 with hJ
  have h₁ : ∀ k ∈ J, ‖P.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3 := fun k hk => (mem_filter.mp hk).2
  have h₂ : ∀ k ∈ Jᶜ, ‖(star m Q).eval (rr b k : ℂ)‖ ≤ yy m b ^ 3 := by
    intro k hk
    have h3 : yy m b ^ 3 < ‖P.eval (rr b k : ℂ)‖ := by
      by_contra hc
      exact (mem_compl.mp hk) (mem_filter.mpr ⟨mem_univ k, not_lt.mp hc⟩)
    have h4 := hF.prod_le h hCD k
    have h5 := pow_pos h.yy_pos 3
    by_contra hc
    push_neg at hc
    have h6 : yy m b ^ 3 * yy m b ^ 3 < ‖P.eval (rr b k : ℂ)‖ * ‖(star m Q).eval (rr b k : ℂ)‖ :=
      mul_lt_mul'' h3 hc h5.le h5.le
    have h7 : yy m b ^ 3 * yy m b ^ 3 = yy m b ^ 6 := by ring
    linarith
  have h₃ := card_le_of_small h hF.degP hF.l1P J h₁
  have h₄ := card_le_of_small h (star_natDegree m Q) ((l1_star hF.degQ).trans hF.l1Q) Jᶜ h₂
  refine ⟨J, ?_, h₁, h₂⟩
  rw [card_compl, h.card] at h₄
  omega

end Decode

/-! ## Lemma 11: `P` and `Q` at `1` and `-1` -/

omit [Fintype κ] in
theorem one_add_rr_div {b : κ → ℕ} (k : κ) :
    (1 - rr b k)⁻¹ * (1 + rr b k) = b k := by
  unfold rr
  have h₁ : (b k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : 1 - ((b k : ℝ) - 1) / (b k + 1) = 2 / (b k + 1) := by field_simp; ring
  have h₃ : 1 + ((b k : ℝ) - 1) / (b k + 1) = 2 * b k / (b k + 1) := by field_simp; ring
  rw [h₂, h₃]
  field_simp

/-- The first part of the proof of Lemma 11, for one polynomial `F` and a set `J` with `m`
elements. -/
theorem ends [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {F : ℂ[X]} (hF : F.natDegree ≤ m)
    (hF1 : l1 F = 1) {J : Finset κ} (hJ : J.card = m)
    (hJF : ∀ k ∈ J, ‖F.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3) :
    1 - yy m b ^ 2 ≤ ‖F.eval 1‖ * (∏ k ∈ J, b k : ℕ) ∧
    |‖F.eval (-1)‖ - ‖F.eval 1‖ * (∏ k ∈ J, b k : ℕ)| ≤ yy m b ^ 2 := by
  have hb : ∀ l, 1 ≤ b l := fun l => (by norm_num : 1 ≤ 2).trans (h.two_le l)
  have hpos : ∀ k, 0 < 1 - rr b k := fun k => sub_pos.mpr (rr_lt_one (hb k))
  have hne : ∀ k, (1 : ℂ) - (rr b k : ℂ) ≠ 0 := fun k => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact_mod_cast (hpos k).ne'
  set E : ℂ[X] := ∏ k ∈ J, C ((1 - (rr b k : ℂ))⁻¹) * (X - C (rr b k : ℂ)) with hE
  have hE1 : E.eval 1 = 1 := by
    rw [hE, eval_prod]
    refine prod_eq_one fun k _ => ?_
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_cancel₀ (hne k)]
  have hEk : ∀ k ∈ J, E.eval (rr b k : ℂ) = 0 := by
    intro k hk
    rw [hE, eval_prod]
    refine prod_eq_zero hk ?_
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_C, sub_self, mul_zero]
  have hbk : ∀ k, (1 - (rr b k : ℂ))⁻¹ * (1 + (rr b k : ℂ)) = b k := fun k => by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (one_add_rr_div (b := b) k)
  have hEm : ‖E.eval (-1)‖ = (∏ k ∈ J, b k : ℕ) := by
    rw [hE, eval_prod, norm_prod, Nat.cast_prod]
    refine prod_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C]
    have : (1 - (rr b k : ℂ))⁻¹ * (-1 - (rr b k : ℂ)) = -(b k : ℂ) := by
      rw [← hbk k]; ring
    rw [this, norm_neg, Complex.norm_natCast]
  have hEl : l1 E ≤ (∏ k ∈ J, b k : ℕ) := by
    rw [hE, Nat.cast_prod]
    refine (l1_prod_le _ _).trans (le_of_eq (prod_congr rfl fun k _ => ?_))
    rw [l1_C_mul, l1_X_sub_C, ← one_add_rr_div (b := b) k, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (rr_nonneg (hb k)), norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k)]
  have hEd : E.natDegree ≤ m := by
    rw [hE, ← hJ]
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ J, (C ((1 - (rr b k : ℂ))⁻¹) * (X - C (rr b k : ℂ))).natDegree ≤ ∑ _k ∈ J, 1 := by
          refine sum_le_sum fun k _ => (natDegree_C_mul_le _ _).trans ?_
          rw [natDegree_X_sub_C]
      _ = J.card := by simp
  -- the difference from `F(1) E` is small
  set T : ℂ[X] := F - C (F.eval 1) * E with hT
  have hTd : T.natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le hF ((natDegree_C_mul_le _ _).trans hEd))
  have hTs : l1 T ≤ yy m b ^ 2 := by
    refine small_l1 h hTd (insertNone J) (by rw [card_insertNone, hJ]) ?_
    intro o ho
    cases o with
    | none =>
      change ‖T.eval 1‖ ≤ _
      rw [hT, eval_sub, eval_mul, eval_C, hE1, mul_one, sub_self, norm_zero]
      exact pow_nonneg h.yy_pos.le 3
    | some k =>
      have hk : k ∈ J := by simpa using ho
      change ‖T.eval (rr b k : ℂ)‖ ≤ _
      rw [hT, eval_sub, eval_mul, eval_C, hEk k hk, mul_zero, sub_zero]
      exact hJF k hk
  have hFT : F = T + C (F.eval 1) * E := by rw [hT]; ring
  constructor
  · have h₁ : l1 F ≤ l1 T + ‖F.eval 1‖ * l1 E := by
      conv_lhs => rw [hFT]
      exact (l1_add_le _ _).trans (by rw [l1_C_mul])
    have h₂ : ‖F.eval 1‖ * l1 E ≤ ‖F.eval 1‖ * (∏ k ∈ J, b k : ℕ) :=
      mul_le_mul_of_nonneg_left hEl (norm_nonneg _)
    rw [hF1] at h₁
    linarith
  · have h₁ : F.eval (-1) - F.eval 1 * E.eval (-1) = T.eval (-1) := by
      rw [hT, eval_sub, eval_mul, eval_C]
    have h₂ : ‖T.eval (-1)‖ ≤ yy m b ^ 2 := (norm_eval_le T (by simp)).trans hTs
    have h₃ := abs_norm_sub_norm_le (F.eval (-1)) (F.eval 1 * E.eval (-1))
    rw [norm_mul, hEm, h₁] at h₃
    exact h₃.trans h₂

/-- Lemma 11 for one polynomial `F` and a set `J` with `m` elements. With `X = ∏_{k ∈ J} b_k` and
`δ = M^(-2m)`, the number `|F(-1) / F(1)|` lies between `(1 - 2δ) X` and `(1 + 2δ) X`, and
`|F(1)|` and `|F(-1)|` are at least `1 / (2B)`. -/
theorem ends_quotient [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {F : ℂ[X]}
    (hF : F.natDegree ≤ m) (hF1 : l1 F = 1) {J : Finset κ} (hJ : J.card = m)
    (hJF : ∀ k ∈ J, ‖F.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3) :
    ((1 - 2 * yy m b ^ 2) * (∏ k ∈ J, b k : ℕ) ≤ ‖F.eval (-1) / F.eval 1‖ ∧
      ‖F.eval (-1) / F.eval 1‖ ≤ (1 + 2 * yy m b ^ 2) * (∏ k ∈ J, b k : ℕ)) ∧
    1 / (2 * (BB b : ℝ)) ≤ ‖F.eval 1‖ ∧ 1 / (2 * (BB b : ℝ)) ≤ ‖F.eval (-1)‖ := by
  obtain ⟨h₁, h₂⟩ := ends h hF hF1 hJ hJF
  obtain ⟨h₃, h₄⟩ := abs_le.mp h₂
  have hδ0 : 0 ≤ yy m b ^ 2 := sq_nonneg _
  have hδ1 := h.delta_lt
  have hB : (4 : ℝ) ≤ BB b := h.B_ge
  have hXB : ((∏ k ∈ J, b k : ℕ) : ℝ) ≤ BB b := by
    exact_mod_cast Nat.le_of_dvd h.B_pos (prod_dvd_prod_of_subset _ _ _ (subset_univ J))
  set X : ℝ := ((∏ k ∈ J, b k : ℕ) : ℝ)
  set δ : ℝ := yy m b ^ 2
  have hp : 0 < ‖F.eval 1‖ := by
    rcases (norm_nonneg (F.eval 1)).eq_or_lt with h5 | h5
    · rw [← h5, zero_mul] at h₁; linarith
    · exact h5
  have h₅ : 0 ≤ δ * (‖F.eval 1‖ * X - 1 / 2) := mul_nonneg hδ0 (by linarith)
  rw [norm_div]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : ‖F.eval 1‖ * X ≤ ‖F.eval 1‖ * BB b := mul_le_mul_of_nonneg_left hXB hp.le
    linarith
  · have h6 : 1 / (2 * (BB b : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- Lemma 11: `P` and `Q` at `1` and `-1`. The set `J` is the one from Lemma 10. -/
theorem Fit.PQ_ends [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ}
    {lam : ℝ} {P Q : ℂ[X]} (hF : Fit m b cc dd lam P Q) {J : Finset κ} (hJ : J.card = m)
    (hJP : ∀ k ∈ J, ‖P.eval (rr b k : ℂ)‖ ≤ yy m b ^ 3)
    (hJQ : ∀ k ∈ Jᶜ, ‖(star m Q).eval (rr b k : ℂ)‖ ≤ yy m b ^ 3) :
    (((1 - 2 * yy m b ^ 2) * (∏ k ∈ J, b k : ℕ) ≤ ‖P.eval (-1) / P.eval 1‖ ∧
      ‖P.eval (-1) / P.eval 1‖ ≤ (1 + 2 * yy m b ^ 2) * (∏ k ∈ J, b k : ℕ)) ∧
      1 / (2 * (BB b : ℝ)) ≤ ‖P.eval 1‖ ∧ 1 / (2 * (BB b : ℝ)) ≤ ‖P.eval (-1)‖) ∧
    ((1 - 2 * yy m b ^ 2) * (∏ k ∈ Jᶜ, b k : ℕ) ≤ ‖Q.eval (-1) / Q.eval 1‖ ∧
      ‖Q.eval (-1) / Q.eval 1‖ ≤ (1 + 2 * yy m b ^ 2) * (∏ k ∈ Jᶜ, b k : ℕ)) ∧
      1 / (2 * (BB b : ℝ)) ≤ ‖Q.eval 1‖ ∧ 1 / (2 * (BB b : ℝ)) ≤ ‖Q.eval (-1)‖ := by
  have hJc : Jᶜ.card = m := by rw [card_compl, h.card, hJ]; omega
  have hs1 : ‖(star m Q).eval 1‖ = ‖Q.eval 1‖ := by
    rw [star_eval_circle hF.degQ (by simp), norm_mul, Complex.norm_conj, one_pow, norm_one, one_mul]
  have hs2 : ‖(star m Q).eval (-1)‖ = ‖Q.eval (-1)‖ := by
    rw [star_eval_circle hF.degQ (by simp), norm_mul, Complex.norm_conj, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
  have hQ := ends_quotient h (star_natDegree m Q) ((l1_star hF.degQ).trans hF.l1Q) hJc hJQ
  rw [norm_div, hs1, hs2, ← norm_div] at hQ
  exact ⟨ends_quotient h hF.degP hF.l1P hJ hJP, hQ⟩

/-! ## Lemma 12: `H` at `1` and `-1` -/

/-- `R(1)` is positive and `R(-1)` has the sign of `(-1)^m`. -/
theorem RR_sgn {m : ℕ} {b : κ → ℕ} (h : Adm m b) (s : Bool) :
    RR m b (sgn s : ℂ) = (sgn s : ℂ) ^ m * (‖RR m b (sgn s : ℂ)‖ : ℂ) := by
  have hb : ∀ l, 1 ≤ b l := fun l => (by norm_num : 1 ≤ 2).trans (h.two_le l)
  suffices hT : ∃ T : ℝ, 0 < T ∧ RR m b (sgn s : ℂ) = (sgn s : ℂ) ^ m * (T : ℂ) by
    obtain ⟨T, hT, h₁⟩ := hT
    have h₂ : ‖RR m b (sgn s : ℂ)‖ = T := by
      rw [h₁, norm_mul, norm_pow, sgn_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT]
    rw [h₂]; exact h₁
  unfold RR
  rcases sgn_cases s with hh | hh <;> rw [hh]
  · refine ⟨∏ k, (1 - rr b k), prod_pos fun k _ => sub_pos.mpr (rr_lt_one (hb k)), ?_⟩
    push_cast
    simp
  · refine ⟨∏ k, (1 + rr b k), prod_pos fun k _ => by have := rr_nonneg (hb k); linarith, ?_⟩
    have h₁ : ∏ k, ((-1 : ℂ) - (rr b k : ℂ)) = ∏ k, (1 + (rr b k : ℂ)) := by
      have : ∀ k, (-1 : ℂ) - (rr b k : ℂ) = -1 * (1 + (rr b k : ℂ)) := fun k => by ring
      simp_rw [this]
      rw [prod_mul_distrib, prod_const, card_univ, h.card, pow_mul]
      norm_num
    rw [h₁, ← inv_pow]
    push_cast
    norm_num

/-- A small relative change of `p` and `q` changes `p / q` by a small relative amount. -/
theorem quotient_change {ε c lam : ℝ} {p0 q0 p1 q1 : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlam : 0 < lam) (hp : 0 < ‖p0‖) (hq : 0 < ‖q0‖) (h₁ : ‖p1 - p0‖ ≤ c) (h₂ : ‖q1 - q0‖ ≤ c)
    (h₃ : c ≤ ε / 4 * ‖p0‖) (h₄ : c ≤ ε / 4 * ‖q0‖) :
    ‖(lam : ℂ) * (p1 / q1) - lam * (p0 / q0)‖ ≤ ε * (lam * (‖p0‖ / ‖q0‖)) := by
  have k₁ : ‖q0‖ / 2 ≤ ‖q1‖ := by
    have h5 := norm_sub_norm_le q0 q1
    rw [norm_sub_rev] at h5
    have h6 : ε / 4 * ‖q0‖ ≤ 1 / 4 * ‖q0‖ := by gcongr
    linarith
  have hq1 : 0 < ‖q1‖ := by linarith
  have hq0' : q0 ≠ 0 := norm_pos_iff.mp hq
  have hq1' : q1 ≠ 0 := norm_pos_iff.mp hq1
  have k₂ : (lam : ℂ) * (p1 / q1) - lam * (p0 / q0) =
      lam * (((p1 - p0) * q0 - p0 * (q1 - q0)) / (q1 * q0)) := by
    field_simp; ring
  have k₃ : ‖(p1 - p0) * q0 - p0 * (q1 - q0)‖ ≤ ε * ‖p0‖ * ‖q1‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h5 : ‖p1 - p0‖ * ‖q0‖ ≤ ε / 4 * ‖p0‖ * ‖q0‖ :=
      mul_le_mul_of_nonneg_right (h₁.trans h₃) hq.le
    have h6 : ‖p0‖ * ‖q1 - q0‖ ≤ ‖p0‖ * (ε / 4 * ‖q0‖) :=
      mul_le_mul_of_nonneg_left (h₂.trans h₄) hp.le
    have h7 : ε * ‖p0‖ * (‖q0‖ / 2) ≤ ε * ‖p0‖ * ‖q1‖ :=
      mul_le_mul_of_nonneg_left k₁ (by positivity)
    linarith
  have k₄ : ‖(p1 - p0) * q0 - p0 * (q1 - q0)‖ / (‖q1‖ * ‖q0‖) ≤ ε * (‖p0‖ / ‖q0‖) := by
    rw [div_le_iff₀ (mul_pos hq1 hq)]
    calc _ ≤ ε * ‖p0‖ * ‖q1‖ := k₃
      _ = ε * (‖p0‖ / ‖q0‖) * (‖q1‖ * ‖q0‖) := by field_simp
  rw [k₂, norm_mul, norm_div, norm_mul q1 q0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hlam]
  calc lam * (‖(p1 - p0) * q0 - p0 * (q1 - q0)‖ / (‖q1‖ * ‖q0‖))
      ≤ lam * (ε * (‖p0‖ / ‖q0‖)) := mul_le_mul_of_nonneg_left k₄ hlam.le
    _ = ε * (lam * (‖p0‖ / ‖q0‖)) := by ring

/-- The last step of Lemma 12, with real numbers only: `t = |H|`, `r = Re (± H)`,
`r' = Re (± H)` at the neighbouring grid point, and `u = |Im (± H)|`. -/
theorem size_of_H {ε y t r r' u : ℝ} (hy : 0 < y) (hy1 : y ≤ 1 / 32) (hε : ε = y ^ 9)
    (h₁ : ε ^ 2 - 2 * ε ^ 3 ≤ r) (h₂ : r' ≤ ε ^ 2 + 2 * ε ^ 3) (h₃ : |r' - r| ≤ ε * t)
    (h₄ : u ≤ y ^ 4 * t) (h₅ : t ≤ |r| + u) (h₆ : |r| ≤ t) :
    ε ^ 2 * (1 - y ^ 2) ≤ t ∧ t ≤ ε ^ 2 * (1 + y ^ 2) := by
  have hy2 : 0 < y ^ 2 := by positivity
  have hy2' : y ^ 2 ≤ 1 / 1000 := by nlinarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεy2 : ε ≤ y ^ 2 / 1000 := by
    have h7 : y ^ 7 ≤ 1 / 1000 := by
      calc y ^ 7 ≤ (1 / 32) ^ 7 := pow_le_pow_left₀ hy.le hy1 7
        _ ≤ 1 / 1000 := by norm_num
    calc ε = y ^ 2 * y ^ 7 := by rw [hε]; ring
      _ ≤ y ^ 2 * (1 / 1000) := by gcongr
      _ = y ^ 2 / 1000 := by ring
  have hy4 : y ^ 4 ≤ y ^ 2 / 1000 := by
    calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
      _ ≤ y ^ 2 * (1 / 1000) := by gcongr
      _ = y ^ 2 / 1000 := by ring
  have hε2 : 0 < ε ^ 2 := by positivity
  have e₁ : ε ^ 2 - 2 * ε ^ 3 = ε ^ 2 * (1 - 2 * ε) := by ring
  have e₂ : ε ^ 2 + 2 * ε ^ 3 = ε ^ 2 * (1 + 2 * ε) := by ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hr : 0 ≤ r := (mul_nonneg hε2.le (by linarith)).trans h₁
  rw [abs_of_nonneg hr] at h₅ h₆
  constructor
  · calc ε ^ 2 * (1 - y ^ 2) ≤ ε ^ 2 * (1 - 2 * ε) := by gcongr; linarith
      _ ≤ t := h₁.trans h₆
  · have h7 := (abs_le.mp h₃).1
    have h8 : (1 - ε - y ^ 4) * t ≤ ε ^ 2 * (1 + 2 * ε) := by linarith
    have h9 : 0 < 1 - ε - y ^ 4 := by linarith
    have h10 : 1 + 2 * ε ≤ (1 + y ^ 2) * (1 - ε - y ^ 4) := by
      have h11 : y ^ 2 * (ε + y ^ 4) ≤ y ^ 2 * (1 / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) hy2.le
      nlinarith
    have h12 : (1 - ε - y ^ 4) * t ≤ (1 - ε - y ^ 4) * (ε ^ 2 * (1 + y ^ 2)) := by
      calc _ ≤ ε ^ 2 * (1 + 2 * ε) := h8
        _ ≤ ε ^ 2 * ((1 + y ^ 2) * (1 - ε - y ^ 4)) := mul_le_mul_of_nonneg_left h10 hε2.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h12 h9

section HEnds
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ}
  (hCD : Approx m b cc dd) {lam : ℝ} {P Q : ℂ[X]} (hF : Fit m b cc dd lam P Q)
include h hCD hF

/-- The imaginary part of `(± 1)^m H(± 1)` is small because `L` is small. -/
theorem Fit.im_small (s : Bool) (hP : 1 / (2 * (BB b : ℝ)) ≤ ‖P.eval (sgn s : ℂ)‖)
    (hQ : 1 / (2 * (BB b : ℝ)) ≤ ‖Q.eval (sgn s : ℂ)‖) :
    |((sgn s : ℂ) ^ m * (lam * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ)))).im| ≤
      yy m b ^ 4 * ‖(lam : ℂ) * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ))‖ := by
  have hy : 0 < yy m b := h.yy_pos
  have hB : (0 : ℝ) < BB b := by exact_mod_cast h.B_pos
  have hBy : (BB b : ℝ) * yy m b ≤ 1 / 8 := h.B_yy
  have hp : ‖(sgn s : ℂ)‖ = 1 := sgn_norm s
  have hpp : (sgn s : ℂ) * sgn s = 1 := by rcases sgn_cases s with hh | hh <;> rw [hh] <;> norm_num
  have hRp := RR_norm_pos hp h
  obtain ⟨c, hc, h1⟩ := hF.scaled h hp
  set A := P.eval (sgn s : ℂ) * conj (Q.eval (sgn s : ℂ) * RR m b (sgn s)) with hA
  set H0 := (lam : ℂ) * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ)) with hH0
  have h2 : RR m b (sgn s) / (‖RR m b (sgn s)‖ : ℂ) = (sgn s : ℂ) ^ m := by
    have hne : (‖RR m b (sgn s)‖ : ℂ) ≠ 0 := by exact_mod_cast hRp.ne'
    rw [div_eq_iff hne]; exact RR_sgn h s
  rw [h2, map_pow, Complex.conj_ofReal, mul_comm] at h1
  have hσ : ‖(sgn s : ℂ) ^ m‖ = 1 := by rw [norm_pow, hp, one_pow]
  have h3 : ‖H0‖ = c * ‖A‖ := by
    have e : ‖(sgn s : ℂ) ^ m * H0‖ = ‖(c : ℂ) * A‖ := by rw [h1]
    rw [norm_mul _ H0, hσ, one_mul, norm_mul (c : ℂ) A, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc] at e
    exact e
  have h4 : |A.im| ≤ yy m b ^ 7 / 2 := by
    have h5 := LL_circle h hF.degP hF.degQ hp
    have h6 := (norm_eval_le (LL m b P Q) hp.le).trans (hF.L_small h hCD)
    have h7 : (sgn s : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, pow_two, hpp, one_pow]
    rw [h5, h7, mul_one, ← hA, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat] at h6
    linarith
  have h5 : 1 / (4 * (BB b : ℝ) ^ 3) ≤ ‖A‖ := by
    rw [hA, norm_mul, Complex.norm_conj, norm_mul]
    have h6 := RR_norm_ge hp h
    calc 1 / (4 * (BB b : ℝ) ^ 3) = 1 / (2 * BB b) * (1 / (2 * BB b) * (1 / BB b)) := by
          field_simp; norm_num
      _ ≤ ‖P.eval (sgn s : ℂ)‖ * (‖Q.eval (sgn s : ℂ)‖ * ‖RR m b (sgn s)‖) := by gcongr
  have h6 : yy m b ^ 7 / 2 ≤ yy m b ^ 4 * ‖A‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h7 : ((BB b : ℝ) * yy m b) ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ (by positivity) hBy 3
    calc yy m b ^ 7 * (4 * (BB b : ℝ) ^ 3) = yy m b ^ 4 * (4 * ((BB b : ℝ) * yy m b) ^ 3) := by ring
      _ ≤ yy m b ^ 4 * 2 := by gcongr; linarith
  rw [h1, Complex.im_ofReal_mul, abs_mul, abs_of_pos hc, h3]
  calc c * |A.im| ≤ c * (yy m b ^ 4 * ‖A‖) := mul_le_mul_of_nonneg_left (h4.trans h6) hc.le
    _ = yy m b ^ 4 * (c * ‖A‖) := by ring

omit hCD in
/-- `H` changes little between `± 1` and the grid point next to it. -/
theorem Fit.change_small (s : Bool) (hP : 1 / (2 * (BB b : ℝ)) ≤ ‖P.eval (sgn s : ℂ)‖)
    (hQ : 1 / (2 * (BB b : ℝ)) ≤ ‖Q.eval (sgn s : ℂ)‖) :
    ‖(lam : ℂ) * (P.eval (point m (eps m b) (.inr (s, 2))) /
        Q.eval (point m (eps m b) (.inr (s, 2)))) -
      lam * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ))‖ ≤
    eps m b * (lam * (‖P.eval (sgn s : ℂ)‖ / ‖Q.eval (sgn s : ℂ)‖)) := by
  have hε : 0 < eps m b := h.eps_pos
  have hε1 : eps m b ≤ 1 / 1000 := h.eps_lt
  have hB : (0 : ℝ) < BB b := by exact_mod_cast h.B_pos
  have hmB : eps m b * (m * (BB b : ℝ)) ≤ 1 / 1000 := h.eps_mB
  have hp : ‖(sgn s : ℂ)‖ = 1 := sgn_norm s
  have hp' : ‖point m (eps m b) (.inr (s, 2))‖ = 1 := point_norm m _ _
  have hpp' : ‖point m (eps m b) (.inr (s, 2)) - sgn s‖ ≤ 2 * eps m b ^ 2 :=
    point_near (by nlinarith) s 2
  have key : ∀ {F : ℂ[X]}, F.natDegree ≤ m → l1 F = 1 →
      ‖F.eval (point m (eps m b) (.inr (s, 2))) - F.eval (sgn s : ℂ)‖ ≤ 2 * m * eps m b ^ 2 := by
    intro F hF1 hF2
    have h1 := norm_eval_sub_le hF1 hp'.le hp.le
    rw [hF2, mul_one] at h1
    refine h1.trans ?_
    calc (m : ℝ) * ‖point m (eps m b) (.inr (s, 2)) - sgn s‖ ≤ m * (2 * eps m b ^ 2) := by gcongr
      _ = 2 * m * eps m b ^ 2 := by ring
  -- `2 m ε² ≤ ε / (8 B)`
  have k3 : 2 * m * eps m b ^ 2 ≤ eps m b / 4 * (1 / (2 * BB b)) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    calc 2 * m * eps m b ^ 2 * (4 * (2 * BB b)) =
          eps m b * (16 * (eps m b * (m * (BB b : ℝ)))) := by ring
      _ ≤ eps m b * 1 := by gcongr; linarith
  exact quotient_change hε (by linarith) hF.lam_pos (lt_of_lt_of_le (by positivity) hP)
    (lt_of_lt_of_le (by positivity) hQ) (key hF.degP hF.l1P) (key hF.degQ hF.l1Q)
    (k3.trans (mul_le_mul_of_nonneg_left hP (by positivity)))
    (k3.trans (mul_le_mul_of_nonneg_left hQ (by positivity)))

/-- Lemma 8(b) at `± 1` and at the grid point next to it. -/
theorem Fit.re_bounds (s : Bool) :
    eps m b ^ 2 - 2 * eps m b ^ 3 ≤
      ((sgn s : ℂ) ^ m * (lam * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ)))).re ∧
    ((sgn s : ℂ) ^ m * (lam * (P.eval (point m (eps m b) (.inr (s, 2))) /
        Q.eval (point m (eps m b) (.inr (s, 2)))))).re ≤ eps m b ^ 2 + 2 * eps m b ^ 3 := by
  have hε : 0 < eps m b := h.eps_pos
  have hε1 : eps m b ≤ 1 / 1000 := h.eps_lt
  have hp : ‖(sgn s : ℂ)‖ = 1 := sgn_norm s
  have hp' : ‖point m (eps m b) (.inr (s, 2))‖ = 1 := point_norm m _ _
  have hpp : (sgn s : ℂ) * sgn s = 1 := by rcases sgn_cases s with hh | hh <;> rw [hh] <;> norm_num
  have hσ : ‖(sgn s : ℂ) ^ m‖ = 1 := by rw [norm_pow, hp, one_pow]
  have hσ2 : (sgn s : ℂ) ^ m * (sgn s : ℂ) ^ m = 1 := by rw [← mul_pow, hpp, one_pow]
  have h3 : 0 < eps m b ^ 3 := by positivity
  have hε5 : eps m b ^ 5 ≤ eps m b ^ 3 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
  constructor
  · have h1 := G_at h hCD (.inr (s, 1))
    rw [point_center] at h1
    have h2 := (forced_real hσ hσ2 (value_center s) h1 (hF.fit _ hp)).1
    linarith
  · have h1 := G_at h hCD (.inr (s, 2))
    have h2 := (forced_real hσ hσ2 (value_side s (by decide)) h1 (hF.fit _ hp')).2
    linarith

/-- Lemma 12. The lower bounds for `P` and `Q` come from Lemma 11. -/
theorem Fit.H_ends (s : Bool) (hP : 1 / (2 * (BB b : ℝ)) ≤ ‖P.eval (sgn s : ℂ)‖)
    (hQ : 1 / (2 * (BB b : ℝ)) ≤ ‖Q.eval (sgn s : ℂ)‖) :
    eps m b ^ 2 * (1 - yy m b ^ 2) ≤ lam * (‖P.eval (sgn s : ℂ)‖ / ‖Q.eval (sgn s : ℂ)‖) ∧
    lam * (‖P.eval (sgn s : ℂ)‖ / ‖Q.eval (sgn s : ℂ)‖) ≤ eps m b ^ 2 * (1 + yy m b ^ 2) := by
  obtain ⟨r1, r2⟩ := hF.re_bounds h hCD s
  have him := hF.im_small h hCD s hP hQ
  have hch := hF.change_small h s hP hQ
  have hσ : ‖(sgn s : ℂ) ^ m‖ = 1 := by rw [norm_pow, sgn_norm, one_pow]
  have hn : ‖(lam : ℂ) * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ))‖ =
      lam * (‖P.eval (sgn s : ℂ)‖ / ‖Q.eval (sgn s : ℂ)‖) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF.lam_pos]
  have hσn : ‖(sgn s : ℂ) ^ m * (lam * (P.eval (sgn s : ℂ) / Q.eval (sgn s : ℂ)))‖ =
      lam * (‖P.eval (sgn s : ℂ)‖ / ‖Q.eval (sgn s : ℂ)‖) := by rw [norm_mul, hσ, one_mul, hn]
  rw [hn] at him
  refine size_of_H h.yy_pos h.yy_le (eps_eq m b) r1 r2 ?_ him ?_ ?_
  · rw [← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hσ, one_mul]
    exact hch
  · rw [← hσn]; exact Complex.norm_le_abs_re_add_abs_im _
  · rw [← hσn]; exact Complex.abs_re_le_norm _

end HEnds

/-! ## Proposition 13 -/

/-- The bounds of Lemma 12 give bounds for the quotient `|H(-1) / H(1)|`. -/
theorem quotient_H {δ E v₁ v₂ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hE : 0 < E)
    (h₁ : E * (1 - δ) ≤ v₁ ∧ v₁ ≤ E * (1 + δ)) (h₂ : E * (1 - δ) ≤ v₂ ∧ v₂ ≤ E * (1 + δ)) :
    1 - 3 * δ ≤ v₂ / v₁ ∧ v₂ / v₁ ≤ 1 + 3 * δ := by
  have h₀ : 0 < E * (1 - δ) := mul_pos hE (by linarith)
  have hv : 0 < v₁ := h₀.trans_le h₁.1
  have hEδ : 0 < E * δ := mul_pos hE hδ
  constructor
  · rw [le_div_iff₀ hv]
    calc (1 - 3 * δ) * v₁ ≤ (1 - 3 * δ) * (E * (1 + δ)) :=
          mul_le_mul_of_nonneg_left h₁.2 (by linarith)
      _ ≤ E * (1 - δ) := by nlinarith [mul_pos hEδ hδ]
      _ ≤ v₂ := h₂.1
  · rw [div_le_iff₀ hv]
    calc v₂ ≤ E * (1 + δ) := h₂.2
      _ ≤ (1 + 3 * δ) * (E * (1 - δ)) := by
          nlinarith [mul_nonneg hEδ.le (by linarith : (0 : ℝ) ≤ 1 - 3 * δ)]
      _ ≤ (1 + 3 * δ) * v₁ := mul_le_mul_of_nonneg_left h₁.1 (by linarith)

/-- The two displayed estimates in the proof of Proposition 13. Here `u = |P(-1) / P(1)|`,
`v = |Q(-1) / Q(1)|` and `w = |H(-1) / H(1)|`. -/
theorem products_close {δ u v w X Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hX : 0 < X)
    (hY : 0 < Y) (huvw : u = w * v)
    (hu : (1 - 2 * δ) * X ≤ u ∧ u ≤ (1 + 2 * δ) * X)
    (hv : (1 - 2 * δ) * Y ≤ v ∧ v ≤ (1 + 2 * δ) * Y)
    (hw : 1 - 3 * δ ≤ w ∧ w ≤ 1 + 3 * δ) :
    (X / Y ≤ (1 + 3 * δ) * (1 + 2 * δ) / (1 - 2 * δ) ∧
      (1 + 3 * δ) * (1 + 2 * δ) / (1 - 2 * δ) ≤ 1 + 8 * δ) ∧
    Y / X ≤ (1 + 2 * δ) / ((1 - 3 * δ) * (1 - 2 * δ)) ∧
      (1 + 2 * δ) / ((1 - 3 * δ) * (1 - 2 * δ)) ≤ 1 + 8 * δ := by
  have d₂ : 0 < 1 - 2 * δ := by linarith
  have d₃ : 0 < 1 - 3 * δ := by linarith
  have hv0 : 0 ≤ v := (mul_pos d₂ hY).le.trans hv.1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ hY d₂]
    calc X * (1 - 2 * δ) = (1 - 2 * δ) * X := mul_comm _ _
      _ ≤ w * v := huvw ▸ hu.1
      _ ≤ (1 + 3 * δ) * v := mul_le_mul_of_nonneg_right hw.2 hv0
      _ ≤ (1 + 3 * δ) * ((1 + 2 * δ) * Y) := mul_le_mul_of_nonneg_left hv.2 (by linarith)
      _ = _ := by ring
  · rw [div_le_iff₀ d₂]
    nlinarith [mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - 22 * δ)]
  · rw [div_le_div_iff₀ hX (mul_pos d₃ d₂)]
    calc Y * ((1 - 3 * δ) * (1 - 2 * δ)) = (1 - 3 * δ) * ((1 - 2 * δ) * Y) := by ring
      _ ≤ (1 - 3 * δ) * v := mul_le_mul_of_nonneg_left hv.1 d₃.le
      _ ≤ w * v := mul_le_mul_of_nonneg_right hw.1 hv0
      _ ≤ (1 + 2 * δ) * X := huvw ▸ hu.2
  · rw [div_le_iff₀ (mul_pos d₃ d₂)]
    nlinarith [mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - 34 * δ), pow_pos hδ 3]

/-- Positive integers whose quotients are below `1 + 1 / B` are equal. -/
theorem nat_eq_of_close {X Y B : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hX : X ≤ B) (hY : Y ≤ B)
    (hB : (B : ℝ) * (8 * δ) < 1) (h₁ : (X : ℝ) ≤ Y * (1 + 8 * δ))
    (h₂ : (Y : ℝ) ≤ X * (1 + 8 * δ)) : X = Y := by
  have hX' : (X : ℝ) ≤ B := by exact_mod_cast hX
  have hY' : (Y : ℝ) ≤ B := by exact_mod_cast hY
  have e₁ : (X : ℝ) * (8 * δ) ≤ B * (8 * δ) := by gcongr
  have e₂ : (Y : ℝ) * (8 * δ) ≤ B * (8 * δ) := by gcongr
  have d₁ : (X : ℝ) < Y + 1 := by linarith
  have d₂ : (Y : ℝ) < X + 1 := by linarith
  have d₃ : X < Y + 1 := by exact_mod_cast d₁
  have d₄ : Y < X + 1 := by exact_mod_cast d₂
  omega

section Sound
variable [DecidableEq κ] {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ}
  (hCD : Approx m b cc dd)
include h hCD

/-- Proposition 13 for a normalized approximation. -/
theorem Fit.split {lam : ℝ} {P Q : ℂ[X]} (hF : Fit m b cc dd lam P Q) :
    ∃ J : Finset κ, J.card = m ∧ ∏ k ∈ J, b k = ∏ k ∈ Jᶜ, b k := by
  obtain ⟨J, hJ, hJP, hJQ⟩ := hF.exists_J h hCD
  refine ⟨J, hJ, ?_⟩
  -- Lemma 11
  obtain ⟨⟨hP, hP1, hP2⟩, hQ, hQ1, hQ2⟩ := hF.PQ_ends h hJ hJP hJQ
  have hδ0 : 0 < yy m b ^ 2 := pow_pos h.yy_pos 2
  have hδ1 : yy m b ^ 2 ≤ 1 / 1000 := h.delta_lt
  have hB0 : (0 : ℝ) < BB b := by exact_mod_cast h.B_pos
  have hlow : 0 < 1 / (2 * (BB b : ℝ)) := by positivity
  -- Lemma 12
  have hsT : (sgn true : ℂ) = 1 := by simp [sgn]
  have hsF : (sgn false : ℂ) = -1 := by simp [sgn]
  have e1 := hF.H_ends h hCD true (by rwa [hsT]) (by rwa [hsT])
  have e2 := hF.H_ends h hCD false (by rwa [hsF]) (by rwa [hsF])
  rw [hsT] at e1
  rw [hsF] at e2
  have hw := quotient_H hδ0 hδ1 (pow_pos h.eps_pos 2) e1 e2
  -- `|P(-1) / P(1)| = |H(-1) / H(1)| |Q(-1) / Q(1)|`
  have huvw : ‖P.eval (-1) / P.eval 1‖ = lam * (‖P.eval (-1)‖ / ‖Q.eval (-1)‖) /
      (lam * (‖P.eval 1‖ / ‖Q.eval 1‖)) * ‖Q.eval (-1) / Q.eval 1‖ := by
    have n₁ := hF.lam_pos.ne'
    have n₂ := (hlow.trans_le hP1).ne'
    have n₃ := (hlow.trans_le hQ1).ne'
    have n₄ := (hlow.trans_le hQ2).ne'
    rw [norm_div, norm_div]
    field_simp
  -- the products are positive and at most `B`
  have hS0 : ∀ S : Finset κ, 0 < ∏ k ∈ S, b k := fun S =>
    prod_pos fun k _ => by have := h.two_le k; omega
  have hSB : ∀ S : Finset κ, ∏ k ∈ S, b k ≤ BB b := fun S =>
    Nat.le_of_dvd h.B_pos (prod_dvd_prod_of_subset _ _ _ (subset_univ S))
  have hX0 : (0 : ℝ) < (∏ k ∈ J, b k : ℕ) := by exact_mod_cast hS0 J
  have hY0 : (0 : ℝ) < (∏ k ∈ Jᶜ, b k : ℕ) := by exact_mod_cast hS0 Jᶜ
  obtain ⟨⟨c₁, c₂⟩, c₃, c₄⟩ := products_close hδ0 hδ1 hX0 hY0 huvw hP hQ hw
  -- integers that are this close are equal
  refine nat_eq_of_close hδ0.le (hSB J) (hSB Jᶜ) ?_ ((div_le_iff₀' hY0).mp (c₁.trans c₂))
    ((div_le_iff₀' hX0).mp (c₃.trans c₄))
  have hy := h.yy_pos
  have h2 := h.B_yy
  have h3 := h.yy_le
  calc (BB b : ℝ) * (8 * yy m b ^ 2) = 8 * (BB b * yy m b) * yy m b := by ring
    _ ≤ 8 * (1 / 8) * (1 / 32) := by gcongr
    _ < 1 := by norm_num

/-- Proposition 13: a rational function `P / Q` with complex coefficients, degree at most `m`,
no poles on the unit circle and error at most one gives a set `J` with equal products.
Stability of `P / Q` is not needed. -/
theorem reverse {P Q : ℂ[X]} (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hden : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0)
    (hfit : ∀ z : ℂ, ‖z‖ = 1 → ‖GG (eps m b) cc dd z - P.eval z / Q.eval z‖ ≤ 1) :
    ∃ J : Finset κ, J.card = m ∧ ∏ k ∈ J, b k = ∏ k ∈ Jᶜ, b k := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hden 1 (by simp) (by simp)
  have hP0 : P ≠ 0 := by
    rintro rfl
    have hε := h.eps_pos
    have hε1 := h.eps_lt
    have h1 := G_at h hCD (.inr (true, 1))
    have h2 : point m (eps m b) (.inr (true, 1)) = 1 := by rw [point_center]; simp [sgn]
    have h3 : value m b (.inr (true, 1)) = (1 : ℂ) * ((1 + eps m b ^ 2 - eps m b ^ 3 : ℝ) : ℂ) := by
      rw [value_center]; simp [sgn]
    rw [h2] at h1
    have h4 := (forced_real (σ := 1) (by simp) (by simp) h3 h1 (hfit 1 (by simp))).1
    simp only [eval_zero, zero_div, mul_zero, Complex.zero_re] at h4
    have h5 : eps m b ^ 3 ≤ eps m b ^ 2 / 4 := by
      calc eps m b ^ 3 = eps m b ^ 2 * eps m b := by ring
        _ ≤ eps m b ^ 2 * (1 / 4) := by gcongr; linarith
        _ = eps m b ^ 2 / 4 := by ring
    have h6 : eps m b ^ 5 ≤ eps m b ^ 2 / 4 := by
      calc eps m b ^ 5 ≤ eps m b ^ 3 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
        _ ≤ _ := h5
    have h7 : 0 < eps m b ^ 2 := by positivity
    linarith
  have hp := l1_pos hP0
  have hq := l1_pos hQ0
  have hpc : (l1 P : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hqc : (l1 Q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have norm_inv' : ∀ {t : ℝ}, 0 < t → ‖(t : ℂ)⁻¹‖ = t⁻¹ := fun ht => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  refine Fit.split (lam := l1 P / l1 Q) (P := C ((l1 P : ℂ)⁻¹) * P) (Q := C ((l1 Q : ℂ)⁻¹) * Q)
    h hCD ⟨(natDegree_C_mul_le _ _).trans hP, (natDegree_C_mul_le _ _).trans hQ, by positivity, ?_,
      ?_, ?_, ?_⟩
  · rw [l1_C_mul, norm_inv' hp, inv_mul_cancel₀ hp.ne']
  · rw [l1_C_mul, norm_inv' hq, inv_mul_cancel₀ hq.ne']
  · intro z hz
    rw [eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hqc) (hden z hz)
  · intro z hz
    have hz' := hden z hz
    have : ((l1 P / l1 Q : ℝ) : ℂ) * (eval z (C ((l1 P : ℂ)⁻¹) * P) / eval z (C ((l1 Q : ℂ)⁻¹) * Q))
        = P.eval z / Q.eval z := by
      rw [eval_mul, eval_C, eval_mul, eval_C]
      push_cast
      field_simp
    rw [this]
    exact hfit z hz

end Sound

end HinfSimple
