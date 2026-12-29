import HinfSimple.Construction

/-!
# The grid points and Lemma 5(b)

* `point_sep`: distinct grid points are at least `ε²/2` apart.
* `G_near`: near the grid point `i`, the function `G` is `value i` times a peak, up to `ε^5`.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

variable {κ : Type*} [Fintype κ]

/-! ## Small numbers -/

section Small
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b)
include h

theorem Adm.B_ge : (4 : ℝ) ≤ BB b := by exact_mod_cast h.four_le

theorem Adm.m_ge : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le

theorem Adm.eps_mul_le {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : c * yy m b ^ 3 ≤ t) :
    eps m b * c ≤ t / 1000 := by
  have hy := h.yy_pos
  have hy' := h.yy_le
  have h₁ : yy m b ^ 6 ≤ 1 / 1000 := by
    calc yy m b ^ 6 ≤ (1 / 32) ^ 6 := pow_le_pow_left₀ hy.le hy' 6
      _ ≤ 1 / 1000 := by norm_num
  have h₂ : 0 ≤ c * yy m b ^ 3 := by positivity
  calc eps m b * c = yy m b ^ 6 * (c * yy m b ^ 3) := by rw [eps_eq]; ring
    _ ≤ 1 / 1000 * (c * yy m b ^ 3) := mul_le_mul_of_nonneg_right h₁ h₂
    _ ≤ 1 / 1000 * t := by linarith
    _ = t / 1000 := by ring

theorem Adm.eps_B3 : eps m b * (BB b : ℝ) ^ 3 ≤ 1 / 1000 := by
  refine h.eps_mul_le (by positivity) ?_
  have h₁ := h.B_yy
  have h₂ : 0 ≤ (BB b : ℝ) * yy m b := mul_nonneg (Nat.cast_nonneg _) h.yy_pos.le
  calc (BB b : ℝ) ^ 3 * yy m b ^ 3 = ((BB b : ℝ) * yy m b) ^ 3 := by ring
    _ ≤ 1 := pow_le_one₀ h₂ (h₁.trans (by norm_num))

theorem Adm.eps_mB2 : eps m b * (m * (BB b : ℝ) ^ 2) ≤ 1 / 1000 := by
  refine h.eps_mul_le (by positivity) ?_
  have h₁ := h.B_yy
  have h₂ : 0 ≤ (BB b : ℝ) * yy m b := mul_nonneg (Nat.cast_nonneg _) h.yy_pos.le
  have h₃ := h.m_yy
  have h₄ : 0 ≤ (m : ℝ) * yy m b := mul_nonneg (Nat.cast_nonneg _) h.yy_pos.le
  calc (m * (BB b : ℝ) ^ 2) * yy m b ^ 3 = (m * yy m b) * ((BB b : ℝ) * yy m b) ^ 2 := by ring
    _ ≤ 1 * 1 := mul_le_mul (h₃.trans (by norm_num))
        (pow_le_one₀ h₂ (h₁.trans (by norm_num))) (by positivity) zero_le_one
    _ = 1 := by norm_num

theorem Adm.eps_mB : eps m b * (m * (BB b : ℝ)) ≤ 1 / 1000 := by
  refine le_trans ?_ h.eps_mB2
  have h₁ := h.B_ge
  have h₂ := h.eps_pos
  have h₃ := h.m_ge
  gcongr
  nlinarith

theorem Adm.eps_m : eps m b * m ≤ 1 / 1000 := by
  refine le_trans ?_ h.eps_mB
  have h₁ := h.B_ge
  have h₂ := h.eps_pos
  have h₃ := h.m_ge
  gcongr
  nlinarith

theorem Adm.eps_B : eps m b * (BB b : ℝ) ≤ 1 / 1000 := by
  refine le_trans ?_ h.eps_B3
  have h₁ := h.B_ge
  have h₂ := h.eps_pos
  gcongr
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ BB b by linarith) (show (0 : ℝ) ≤ BB b by linarith)]

theorem Adm.eps_lt : eps m b ≤ 1 / 1000 := by
  refine le_trans ?_ h.eps_m
  have h₂ := h.eps_pos
  have h₃ := h.m_ge
  nlinarith

end Small

/-! ## The grid points -/

theorem sgn_cases (s : Bool) : (sgn s : ℂ) = 1 ∨ (sgn s : ℂ) = -1 := by
  cases s <;> simp [sgn]

theorem sgn_norm (s : Bool) : ‖(sgn s : ℂ)‖ = 1 := by
  rcases sgn_cases s with h | h <;> rw [h] <;> simp

theorem point_norm (m : ℕ) (ε : ℝ) (i : Grid m) : ‖point m ε i‖ = 1 := by
  rcases i with j | ⟨s, t⟩
  · exact root_norm m j
  · unfold point
    rw [norm_mul, sgn_norm, one_mul]
    exact Complex.norm_exp_ofReal_mul_I _

/-- The offsets `-1, 0, 1`. -/
theorem offset_abs (t : Fin 3) : |((t : ℕ) : ℝ) - 1| ≤ 1 := by
  fin_cases t <;> norm_num

/-- The points next to `1` or `-1` are within `2 ε²`. -/
theorem point_near {m : ℕ} {ε : ℝ} (hε : ε ^ 2 ≤ 1) (s : Bool) (t : Fin 3) :
    ‖point m ε (.inr (s, t)) - sgn s‖ ≤ 2 * ε ^ 2 := by
  have h₁ : |(((t : ℕ) : ℝ) - 1) * ε ^ 2| ≤ ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_of_le_one_left (sq_nonneg ε) (offset_abs t)
  have h₂ := norm_exp_sub_one_le_two (h₁.trans hε)
  have h₃ : point m ε (.inr (s, t)) - sgn s = (sgn s : ℂ) *
      (Complex.exp (((((t : ℕ) : ℝ) - 1) * ε ^ 2 : ℝ) * Complex.I) - 1) := by
    unfold point; ring
  rw [h₃, norm_mul, sgn_norm, one_mul]
  exact h₂.trans (by linarith)

theorem point_center (m : ℕ) (ε : ℝ) (s : Bool) : point m ε (.inr (s, 1)) = sgn s := by
  unfold point
  simp

/-- Distinct grid points are at least `ε²/2` apart. -/
theorem point_sep {m : ℕ} {ε : ℝ} (hε : (4 * m + 2) * ε ^ 2 ≤ 1 / 4) {i j : Grid m} (hij : i ≠ j) :
    ε ^ 2 / 2 ≤ ‖point m ε i - point m ε j‖ := by
  have hn : (2 : ℝ) ≤ 4 * m + 2 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hn0 : (0 : ℝ) < 4 * m + 2 := by linarith
  have h0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε1 : ε ^ 2 ≤ 1 / 8 := by nlinarith
  have h1n : 4 * ε ^ 2 ≤ 1 / (4 * m + 2 : ℝ) := by rw [le_div_iff₀ hn0]; linarith
  -- a solution of `z^(4m+2) = -1` and a point next to `1` or `-1`
  have mixed : ∀ (j : Fin (4 * m + 2)) (s : Bool) (t : Fin 3),
      ε ^ 2 / 2 ≤ ‖point m ε (.inl j) - point m ε (.inr (s, t))‖ := by
    intro j s t
    have h₁ := root_dist_sign j (sgn_cases s)
    have h₂ := point_near (m := m) (ε := ε) (by linarith) s t
    have h₃ : ‖root m j - sgn s‖ ≤ ‖point m ε (.inl j) - point m ε (.inr (s, t))‖ +
        ‖point m ε (.inr (s, t)) - sgn s‖ := by
      have := norm_add_le (point m ε (.inl j) - point m ε (.inr (s, t)))
        (point m ε (.inr (s, t)) - sgn s)
      rwa [sub_add_sub_cancel] at this
    have h₄ : 2 / (4 * m + 2 : ℝ) = 2 * (1 / (4 * m + 2 : ℝ)) := by ring
    linarith
  rcases i with i | ⟨s, t⟩ <;> rcases j with j | ⟨s', t'⟩
  · have hne : i ≠ j := fun hh => hij (by rw [hh])
    have := root_dist hne
    change _ ≤ ‖root m i - root m j‖
    linarith
  · exact mixed i s' t'
  · rw [norm_sub_rev]; exact mixed j s t
  · by_cases hs : s = s'
    · subst hs
      have ht : t ≠ t' := fun hh => hij (by rw [hh])
      set x : ℝ := (((t : ℕ) : ℝ) - 1) * ε ^ 2
      set x' : ℝ := (((t' : ℕ) : ℝ) - 1) * ε ^ 2
      have h₁ : point m ε (.inr (s, t)) - point m ε (.inr (s, t')) =
          (sgn s : ℂ) * (Complex.exp ((x' : ℂ) * Complex.I) *
            (Complex.exp (((x - x' : ℝ) : ℂ) * Complex.I) - 1)) := by
        have : Complex.exp ((x' : ℂ) * Complex.I) * Complex.exp (((x - x' : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((x : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_sub, this, mul_one, mul_sub]
        rfl
      have h₂ : |x - x'| = |((t : ℕ) : ℝ) - (t' : ℕ)| * ε ^ 2 := by
        have h3 : x - x' = (((t : ℕ) : ℝ) - (t' : ℕ)) * ε ^ 2 := by ring
        rw [h3, abs_mul, abs_of_nonneg h0]
      have h₃ : 1 ≤ |((t : ℕ) : ℝ) - (t' : ℕ)| ∧ |((t : ℕ) : ℝ) - (t' : ℕ)| ≤ 2 := by
        fin_cases t <;> fin_cases t' <;> first | exact absurd rfl ht | norm_num
      have h₄ := half_le_norm_exp_sub_one (t := x - x') (by rw [h₂]; nlinarith [h₃.2])
      rw [h₁, norm_mul, sgn_norm, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine le_trans ?_ h₄
      rw [h₂]
      nlinarith [h₃.1]
    · have h₁ := point_near (m := m) (ε := ε) (by linarith) s t
      have h₂ := point_near (m := m) (ε := ε) (by linarith) s' t'
      have h₃ : ‖(sgn s : ℂ) - sgn s'‖ = 2 := by
        cases s <;> cases s' <;> first | exact absurd rfl hs | (simp [sgn]; norm_num)
      have h₄ : (sgn s : ℂ) - sgn s' = (point m ε (.inr (s, t)) - point m ε (.inr (s', t'))) -
          (point m ε (.inr (s, t)) - sgn s) + (point m ε (.inr (s', t')) - sgn s') := by ring
      have h₅ := norm_add_le ((point m ε (.inr (s, t)) - point m ε (.inr (s', t'))) -
          (point m ε (.inr (s, t)) - sgn s)) (point m ε (.inr (s', t')) - sgn s')
      have h₆ := norm_sub_le (point m ε (.inr (s, t)) - point m ε (.inr (s', t')))
          (point m ε (.inr (s, t)) - sgn s)
      rw [← h₄, h₃] at h₅
      linarith

/-! ## The prescribed values -/

/-- The value at a solution of `z^(4m+2) = -1` is `2ε ± i (1 - 2ε²)` times `R / |R|`. -/
theorem value_root {m : ℕ} {b : κ → ℕ} (j : Fin (4 * m + 2)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ root m j ^ (2 * m + 1) = s * Complex.I ∧
      value m b (.inl j) = (((2 * eps m b : ℝ) : ℂ) + (((1 - 2 * eps m b ^ 2) * s : ℝ) : ℂ) *
        Complex.I) * (RR m b (root m j) / (‖RR m b (root m j)‖ : ℂ)) := by
  obtain ⟨s, hs, h⟩ := root_half m j
  refine ⟨s, hs, h, ?_⟩
  simp only [value, h]
  push_cast
  ring

/-- The value at `1` and at `-1`. -/
theorem value_center {m : ℕ} {b : κ → ℕ} (s : Bool) : value m b (.inr (s, 1)) =
    (sgn s : ℂ) ^ m * ((1 + eps m b ^ 2 - eps m b ^ 3 : ℝ) : ℂ) := by
  change (sgn s : ℂ) ^ m * ((if (1 : Fin 3) = 1 then 1 + eps m b ^ 2 - eps m b ^ 3 else
    -1 + eps m b ^ 2 + eps m b ^ 3 : ℝ) : ℂ) = _
  rw [if_pos rfl]

/-- The value next to `1` and next to `-1`. -/
theorem value_side {m : ℕ} {b : κ → ℕ} (s : Bool) {t : Fin 3} (ht : t ≠ 1) :
    value m b (.inr (s, t)) = (sgn s : ℂ) ^ m * ((-1 + eps m b ^ 2 + eps m b ^ 3 : ℝ) : ℂ) := by
  change (sgn s : ℂ) ^ m * ((if t = 1 then 1 + eps m b ^ 2 - eps m b ^ 3 else
    -1 + eps m b ^ 2 + eps m b ^ 3 : ℝ) : ℂ) = _
  rw [if_neg ht]

theorem value_norm_le {m : ℕ} {b : κ → ℕ} (h : Adm m b) (i : Grid m) : ‖value m b i‖ ≤ 2 := by
  have h₁ := h.eps_pos
  have h₂ := h.eps_lt
  rcases i with j | ⟨s, t⟩
  · obtain ⟨s, hs, _, hv⟩ := value_root (b := b) j
    rw [hv, norm_mul, norm_div, Complex.norm_real, norm_norm,
      div_self (RR_norm_pos (root_norm m j) h).ne', mul_one]
    refine (norm_add_le _ _).trans ?_
    have e₁ : |2 * eps m b| = 2 * eps m b := abs_of_nonneg (by linarith)
    have e₂ : |(1 - 2 * eps m b ^ 2) * s| = 1 - 2 * eps m b ^ 2 := by
      have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [abs_mul, this, mul_one, abs_of_nonneg (by nlinarith)]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, e₁, e₂]
    nlinarith [sq_nonneg (eps m b)]
  · unfold value
    rw [norm_mul, norm_pow, sgn_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₃ : eps m b ^ 2 ≤ 1 / 4 := by nlinarith
    have h₄ : 0 ≤ eps m b ^ 2 := sq_nonneg _
    have h₅ : 0 ≤ eps m b ^ 3 := by positivity
    have h₆ : eps m b ^ 3 ≤ 1 / 4 := by nlinarith [mul_nonneg h₁.le h₄]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-! ## The peaks -/

theorem kernel_den_sq (ρ : ℝ) (w : ℂ) :
    ‖1 + (ρ : ℂ) - w‖ ^ 2 = ρ ^ 2 + 2 * ρ * (1 - w.re) + ‖1 - w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
    Complex.add_im, Complex.one_im, Complex.ofReal_im]
  ring

theorem re_le_one {w : ℂ} (hw : ‖w‖ = 1) : w.re ≤ 1 := by
  have := Complex.abs_re_le_norm w
  rw [hw] at this
  exact (le_abs_self _).trans this

section Kernel
variable {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ = 1)
include hρ hw

theorem kernel_den_ge : ρ ≤ ‖1 + (ρ : ℂ) - w‖ := by
  have h := kernel_den_sq ρ w
  have h₁ := re_le_one hw
  have h₂ : 0 ≤ 2 * ρ * (1 - w.re) := mul_nonneg (by positivity) (by linarith)
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖1 - w‖]) (norm_nonneg _)

theorem kernel_den_ge_dist : ‖1 - w‖ ≤ ‖1 + (ρ : ℂ) - w‖ := by
  have h := kernel_den_sq ρ w
  have h₁ := re_le_one hw
  have h₂ : 0 ≤ 2 * ρ * (1 - w.re) := mul_nonneg (by positivity) (by linarith)
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ρ]) (norm_nonneg _)

/-- `|K|² + |1 - K|² ≤ 1` for a peak `K`. -/
theorem kernel_sq :
    ‖(ρ : ℂ) / (1 + ρ - w)‖ ^ 2 + ‖1 - (ρ : ℂ) / (1 + ρ - w)‖ ^ 2 ≤ 1 := by
  have h := kernel_den_sq ρ w
  have h₁ := re_le_one hw
  have hpos : 0 < ‖1 + (ρ : ℂ) - w‖ := lt_of_lt_of_le hρ (kernel_den_ge hρ hw)
  have hne : 1 + (ρ : ℂ) - w ≠ 0 := norm_pos_iff.mp hpos
  have h₂ : 1 - (ρ : ℂ) / (1 + ρ - w) = (1 - w) / (1 + ρ - w) := by
    field_simp; ring
  rw [h₂, norm_div, norm_div, div_pow, div_pow, ← add_div, div_le_one (by positivity), h,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h₃ : 0 ≤ 2 * ρ * (1 - w.re) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Rounding the center and the weight of a peak changes it only a little. -/
theorem peak_round {c d g : ℂ} {δ : ℝ} (hc : ‖c - w‖ ≤ δ) (hd : ‖d - g‖ ≤ δ) (hg : ‖g‖ ≤ 2)
    (hδ : δ ≤ ρ / 2) :
    ‖d * ρ / (1 + ρ - c) - g * (ρ / (1 + ρ - w))‖ ≤ 2 * δ + 4 * δ / ρ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hc
  have h₁ := kernel_den_ge hρ hw
  have h₂ : ρ / 2 ≤ ‖1 + (ρ : ℂ) - c‖ := by
    have h3 : 1 + (ρ : ℂ) - w = (1 + ρ - c) + (c - w) := by ring
    have h4 := norm_add_le (1 + (ρ : ℂ) - c) (c - w)
    rw [← h3] at h4
    linarith
  have hne₁ : 1 + (ρ : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρ h₁)
  have hne₂ : 1 + (ρ : ℂ) - c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h₂)
  have h₃ : d * ρ / (1 + ρ - c) - g * (ρ / (1 + ρ - w)) =
      (d - g) * (ρ / (1 + ρ - c)) + g * (ρ * (c - w) / ((1 + ρ - c) * (1 + ρ - w))) := by
    field_simp; ring
  have hρn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  rw [h₃]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, hρn]
    have h4 : ρ / ‖1 + (ρ : ℂ) - c‖ ≤ 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h₂)]; linarith
    calc ‖d - g‖ * (ρ / ‖1 + (ρ : ℂ) - c‖) ≤ δ * 2 :=
          mul_le_mul hd h4 (by positivity) hδ0
      _ = 2 * δ := by ring
  · rw [norm_mul, norm_div, norm_mul, norm_mul, hρn]
    have h5 : ρ * ‖c - w‖ / (‖1 + (ρ : ℂ) - c‖ * ‖1 + (ρ : ℂ) - w‖) ≤ ρ * δ / (ρ / 2 * ρ) := by
      gcongr
    calc ‖g‖ * (ρ * ‖c - w‖ / (‖1 + (ρ : ℂ) - c‖ * ‖1 + (ρ : ℂ) - w‖))
        ≤ 2 * (ρ * δ / (ρ / 2 * ρ)) := mul_le_mul hg h5 (by positivity) (by norm_num)
      _ = 4 * δ / ρ := by field_simp; ring

end Kernel

/-! ## Lemma 5(b) -/

theorem conj_mul_dist {p z : ℂ} (hp : ‖p‖ = 1) : ‖1 - conj p * z‖ = ‖z - p‖ := by
  have h := conj_mul_self_of_norm hp
  have : z - p = -(p * (1 - conj p * z)) := by linear_combination (-z) * h
  rw [this, norm_neg, norm_mul, hp, one_mul]

theorem conj_mul_norm {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) : ‖conj p * z‖ = 1 := by
  rw [norm_mul, Complex.norm_conj, hp, hz, one_mul]

/-- The peak at the grid point `p`. -/
noncomputable def peak (ε : ℝ) (p z : ℂ) : ℂ := (ε : ℂ) ^ 8 / (1 + (ε : ℂ) ^ 8 - conj p * z)

theorem card_grid (m : ℕ) : Fintype.card (Grid m) = 4 * m + 8 := by
  simp [Grid]

/-- Lemma 5(b): near its closest grid point, `G` is one peak, up to `ε^5`. -/
theorem G_near {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ} (hCD : Approx m b cc dd)
    {z : ℂ} (hz : ‖z‖ = 1) (i : Grid m)
    (hi : ∀ j, ‖z - point m (eps m b) i‖ ≤ ‖z - point m (eps m b) j‖) :
    ‖GG (eps m b) cc dd z - value m b i * peak (eps m b) (point m (eps m b) i) z‖
      ≤ eps m b ^ 5 := by
  classical
  set ε := eps m b with hεdef
  have hε : 0 < ε := h.eps_pos
  have hε1 : ε ≤ 1 / 1000 := h.eps_lt
  have hεm : ε * m ≤ 1 / 1000 := h.eps_m
  have hm : (1 : ℝ) ≤ m := h.m_ge
  have hρ : (0 : ℝ) < ε ^ 8 := by positivity
  have hsep : (4 * (m : ℝ) + 2) * ε ^ 2 ≤ 1 / 4 := by nlinarith
  -- every term is close to an exact peak
  have h₁ : ∀ j, ‖dd j * (ε : ℂ) ^ 8 / (1 + (ε : ℂ) ^ 8 - cc j * z) -
      value m b j * peak ε (point m ε j) z‖ ≤ 5 * ε ^ 12 := by
    intro j
    have hw := conj_mul_norm (point_norm m ε j) hz
    have hc : ‖cc j * z - conj (point m ε j) * z‖ ≤ ε ^ 20 := by
      rw [← sub_mul, norm_mul, hz, mul_one]; exact hCD.centers j
    have hδ : ε ^ 20 ≤ ε ^ 8 / 2 := by
      have : ε ^ 12 ≤ 1 / 2 := by
        calc ε ^ 12 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
          _ ≤ 1 / 2 := by linarith
      calc ε ^ 20 = ε ^ 8 * ε ^ 12 := by ring
        _ ≤ ε ^ 8 * (1 / 2) := by gcongr
        _ = ε ^ 8 / 2 := by ring
    have h3 := peak_round hρ hw hc (hCD.weights j) (value_norm_le h j) hδ
    push_cast at h3
    unfold peak
    refine h3.trans ?_
    have h4 : 4 * ε ^ 20 / ε ^ 8 = 4 * ε ^ 12 := by field_simp
    rw [h4]
    have h5 : ε ^ 20 ≤ ε ^ 12 * (1 / 2) := by
      have : ε ^ 8 ≤ 1 / 2 := by
        calc ε ^ 8 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
          _ ≤ 1 / 2 := by linarith
      calc ε ^ 20 = ε ^ 12 * ε ^ 8 := by ring
        _ ≤ ε ^ 12 * (1 / 2) := by gcongr
    linarith
  -- the peaks at the other grid points are small
  have h₂ : ∀ j, j ≠ i → ‖value m b j * peak ε (point m ε j) z‖ ≤ 8 * ε ^ 6 := by
    intro j hj
    have hw := conj_mul_norm (point_norm m ε j) hz
    have h3 : ε ^ 2 / 4 ≤ ‖z - point m ε j‖ := by
      have h4 := point_sep hsep hj
      have h5 := norm_sub_le (z - point m ε i) (z - point m ε j)
      rw [sub_sub_sub_cancel_left] at h5
      have := hi j
      linarith
    have h4 : ε ^ 2 / 4 ≤ ‖1 + ((ε ^ 8 : ℝ) : ℂ) - conj (point m ε j) * z‖ := by
      refine h3.trans ?_
      rw [← conj_mul_dist (point_norm m ε j)]
      exact kernel_den_ge_dist hρ hw
    push_cast at h4
    unfold peak
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have h5 : ε ^ 8 / ‖1 + (ε : ℂ) ^ 8 - conj (point m ε j) * z‖ ≤ ε ^ 8 / (ε ^ 2 / 4) := by
      gcongr
    calc ‖value m b j‖ * (ε ^ 8 / ‖1 + (ε : ℂ) ^ 8 - conj (point m ε j) * z‖)
        ≤ 2 * (ε ^ 8 / (ε ^ 2 / 4)) :=
          mul_le_mul (value_norm_le h j) h5 (by positivity) (by norm_num)
      _ = 8 * ε ^ 6 := by field_simp; ring
  -- add up
  have h₃ : GG ε cc dd z - value m b i * peak ε (point m ε i) z =
      ∑ j, (dd j * (ε : ℂ) ^ 8 / (1 + (ε : ℂ) ^ 8 - cc j * z) -
        value m b j * peak ε (point m ε j) z) +
      ∑ j ∈ univ.erase i, value m b j * peak ε (point m ε j) z := by
    have h₄ := add_sum_erase univ (fun j => value m b j * peak ε (point m ε j) z) (mem_univ i)
    unfold GG
    rw [sum_sub_distrib, ← h₄]
    ring
  rw [h₃]
  refine (norm_add_le _ _).trans ?_
  have h₄ : ‖∑ j, (dd j * (ε : ℂ) ^ 8 / (1 + (ε : ℂ) ^ 8 - cc j * z) -
        value m b j * peak ε (point m ε j) z)‖ ≤ (4 * m + 8) * (5 * ε ^ 12) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => h₁ j).trans ?_)
    rw [sum_const, card_univ, card_grid, nsmul_eq_mul]
    push_cast
    exact le_rfl
  have h₅ : ‖∑ j ∈ univ.erase i, value m b j * peak ε (point m ε j) z‖
      ≤ (4 * m + 8) * (8 * ε ^ 6) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj => h₂ j (ne_of_mem_erase hj)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have : ((univ.erase i).card : ℝ) ≤ 4 * m + 8 := by
      have h6 : (univ.erase i).card ≤ 4 * m + 8 := by
        rw [← card_grid m, ← card_univ]; exact card_le_card (erase_subset _ _)
      exact_mod_cast h6
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h₆ : ε ^ 12 ≤ ε ^ 6 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
  have h₇ : (4 * (m : ℝ) + 8) * (13 * ε) ≤ 1 := by nlinarith
  calc _ ≤ (4 * (m : ℝ) + 8) * (5 * ε ^ 12) + (4 * m + 8) * (8 * ε ^ 6) := add_le_add h₄ h₅
    _ ≤ (4 * (m : ℝ) + 8) * (5 * ε ^ 6) + (4 * m + 8) * (8 * ε ^ 6) := by gcongr
    _ = (4 * (m : ℝ) + 8) * (13 * ε) * ε ^ 5 := by ring
    _ ≤ 1 * ε ^ 5 := by gcongr
    _ = ε ^ 5 := one_mul _

/-- `G` takes the prescribed values at the grid points, up to `ε^5`. -/
theorem G_at {m : ℕ} {b : κ → ℕ} (h : Adm m b) {cc dd : Grid m → ℂ} (hCD : Approx m b cc dd)
    (i : Grid m) : ‖GG (eps m b) cc dd (point m (eps m b) i) - value m b i‖ ≤ eps m b ^ 5 := by
  have hp := point_norm m (eps m b) i
  have h₁ := G_near h hCD hp i (fun j => by rw [sub_self, norm_zero]; exact norm_nonneg _)
  have h₂ : peak (eps m b) (point m (eps m b) i) (point m (eps m b) i) = 1 := by
    unfold peak
    rw [mul_comm, conj_mul_self_of_norm hp]
    have : (eps m b : ℂ) ≠ 0 := by exact_mod_cast h.eps_pos.ne'
    rw [add_sub_cancel_left, div_self (pow_ne_zero 8 this)]
  rwa [h₂, mul_one] at h₁

end HinfSimple
