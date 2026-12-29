import HinfSimple.Circle

/-!
# The construction

The definitions follow Section II of the paper. The integers `b_k` are indexed by an arbitrary
finite type `κ` with `2m` elements.

* `rr b k` is `r_k = (b_k - 1) / (b_k + 1)`, `RR m b z` is `R(z) = z^(-m) ∏ (z - r_k)`,
  `BB b` is `B = ∏ b_k`, `MM m b` is `M = 8 m B`, `eps m b` is `ε = M^(-9m)`.
* `point m ε i` are the `4m+8` grid points: the solutions of `z^(4m+2) = -1`, the points `1`
  and `-1`, and the points `± exp (± i ε²)` next to them.
* `value m b i` is the value prescribed at the grid point `i` in Table I.
* `GG ε cc dd z = ∑ D_i ε^8 / (1 + ε^8 - C_i z)` is the function `G`.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

variable {κ : Type*} [Fintype κ]

/-! ## Definitions -/

/-- `r_k = (b_k - 1) / (b_k + 1)` -/
noncomputable def rr (b : κ → ℕ) (k : κ) : ℝ := ((b k : ℝ) - 1) / ((b k : ℝ) + 1)

/-- `R(z) = z^(-m) ∏ (z - r_k)` -/
noncomputable def RR (m : ℕ) (b : κ → ℕ) (z : ℂ) : ℂ := (z ^ m)⁻¹ * ∏ k, (z - (rr b k : ℂ))

/-- `B = ∏ b_k` -/
def BB (b : κ → ℕ) : ℕ := ∏ k, b k

/-- `M = 8 m B` -/
def MM (m : ℕ) (b : κ → ℕ) : ℕ := 8 * m * BB b

/-- `ε = M^(-9m)` -/
noncomputable def eps (m : ℕ) (b : κ → ℕ) : ℝ := ((MM m b : ℝ) ^ (9 * m))⁻¹

/-- Names for the `4m+8` grid points: `inl j` is a solution of `z^(4m+2) = -1`, and
`inr (s, t)` is `± exp (i (t - 1) ε²)` with `t - 1` equal to `-1`, `0` or `1`. -/
abbrev Grid (m : ℕ) := Fin (4 * m + 2) ⊕ (Bool × Fin 3)

/-- The sign `1` or `-1`. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- The grid points. -/
noncomputable def point (m : ℕ) (ε : ℝ) : Grid m → ℂ
  | .inl j => root m j
  | .inr (s, t) => (sgn s : ℂ) *
      Complex.exp (((((t : ℕ) : ℝ) - 1) * ε ^ 2 : ℝ) * Complex.I)

/-- The prescribed values of `G`, Table I of the paper. -/
noncomputable def value (m : ℕ) (b : κ → ℕ) : Grid m → ℂ
  | .inl j => (2 * (eps m b : ℂ) + (1 - 2 * (eps m b : ℂ) ^ 2) * root m j ^ (2 * m + 1)) *
      (RR m b (root m j) / (‖RR m b (root m j)‖ : ℂ))
  | .inr (s, t) => (sgn s : ℂ) ^ m *
      ((if t = 1 then 1 + eps m b ^ 2 - eps m b ^ 3 else -1 + eps m b ^ 2 + eps m b ^ 3 : ℝ) : ℂ)

/-- The function `G`. -/
noncomputable def GG {m : ℕ} (ε : ℝ) (cc dd : Grid m → ℂ) (z : ℂ) : ℂ :=
  ∑ i, dd i * (ε : ℂ) ^ 8 / (1 + (ε : ℂ) ^ 8 - cc i * z)

/-- The numbers `C_i` and `D_i` are within `ε^20` of the conjugate grid point and of the
prescribed value. -/
structure Approx (m : ℕ) (b : κ → ℕ) (cc dd : Grid m → ℂ) : Prop where
  centers : ∀ i, ‖cc i - conj (point m (eps m b) i)‖ ≤ eps m b ^ 20
  weights : ∀ i, ‖dd i - value m b i‖ ≤ eps m b ^ 20

/-- The integers `b_k` are `2m` distinct integers, all at least two. -/
structure Adm (m : ℕ) (b : κ → ℕ) : Prop where
  one_le : 1 ≤ m
  card : Fintype.card κ = 2 * m
  two_le : ∀ k, 2 ≤ b k
  inj : Function.Injective b

/-! ## Sizes -/

/-- `M^(-m)`. All error terms are powers of this number. -/
noncomputable def yy (m : ℕ) (b : κ → ℕ) : ℝ := ((MM m b : ℝ) ^ m)⁻¹

theorem eps_eq (m : ℕ) (b : κ → ℕ) : eps m b = yy m b ^ 9 := by
  unfold eps yy
  rw [inv_pow, ← pow_mul, mul_comm m 9]

section Sizes
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b)
include h

theorem Adm.four_pow_le : 4 ^ m ≤ BB b := by
  unfold BB
  calc 4 ^ m = ∏ _k : κ, 2 := by
        rw [prod_const, card_univ, h.card, pow_mul]; norm_num
    _ ≤ ∏ k, b k := prod_le_prod' fun k _ => h.two_le k

theorem Adm.four_le : 4 ≤ BB b :=
  (Nat.le_self_pow (by have := h.one_le; omega) 4).trans h.four_pow_le

theorem Adm.thirtytwo_le : 32 ≤ MM m b := by
  have h₁ := h.one_le
  have h₂ := h.four_le
  unfold MM
  nlinarith

theorem Adm.MM_le_pow : MM m b ≤ MM m b ^ m :=
  Nat.le_self_pow (by have := h.one_le; omega) _

theorem Adm.yy_pos : 0 < yy m b := by
  have : 0 < MM m b := by have := h.thirtytwo_le; omega
  unfold yy
  positivity

theorem Adm.eps_pos : 0 < eps m b := by rw [eps_eq]; exact pow_pos h.yy_pos 9

theorem Adm.mul_yy_le_one {c : ℕ} (hc : c ≤ MM m b ^ m) : (c : ℝ) * yy m b ≤ 1 := by
  have hM : 0 < MM m b := by have := h.thirtytwo_le; omega
  have h₁ : (0 : ℝ) < (MM m b : ℝ) ^ m := by positivity
  unfold yy
  rw [← div_eq_mul_inv, div_le_one h₁]
  exact_mod_cast hc

/-- `8 m B M^(-m) ≤ 1` -/
theorem Adm.mB_yy : 8 * (m : ℝ) * BB b * yy m b ≤ 1 := by
  have := h.mul_yy_le_one h.MM_le_pow
  unfold MM at this
  push_cast at this
  exact this

theorem Adm.yy_le : yy m b ≤ 1 / 32 := by
  have h₁ := h.mul_yy_le_one (h.thirtytwo_le.trans h.MM_le_pow)
  push_cast at h₁
  linarith

/-- `B M^(-m) ≤ 1/8` -/
theorem Adm.B_yy : (BB b : ℝ) * yy m b ≤ 1 / 8 := by
  have h₁ := h.mB_yy
  have h₂ : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  have h₃ : 0 ≤ (BB b : ℝ) * yy m b := mul_nonneg (Nat.cast_nonneg _) h.yy_pos.le
  nlinarith

/-- `m M^(-m) ≤ 1/32` -/
theorem Adm.m_yy : (m : ℝ) * yy m b ≤ 1 / 32 := by
  have h₁ := h.mB_yy
  have h₂ : (4 : ℝ) ≤ BB b := by exact_mod_cast h.four_le
  have h₃ : 0 ≤ (m : ℝ) * yy m b := mul_nonneg (Nat.cast_nonneg _) h.yy_pos.le
  nlinarith

/-- The constant of the interpolation bound: `(m+1) (2B)^m M^(-m) ≤ 1` -/
theorem Adm.interp_yy : ((m : ℝ) + 1) * (2 * BB b) ^ m * yy m b ≤ 1 := by
  have hm := h.one_le
  have h₁ : (m + 1) * (2 * BB b) ^ m ≤ MM m b ^ m := by
    have h₂ : m + 1 ≤ (4 * m) ^ m := by
      calc m + 1 ≤ 4 * m := by omega
        _ ≤ (4 * m) ^ m := Nat.le_self_pow (by omega) _
    calc (m + 1) * (2 * BB b) ^ m ≤ (4 * m) ^ m * (2 * BB b) ^ m := Nat.mul_le_mul_right _ h₂
      _ = MM m b ^ m := by rw [← mul_pow]; unfold MM; congr 1; ring
  have := h.mul_yy_le_one h₁
  push_cast at this
  exact this

/-- The constant of the averaging argument: `6 (4m+1)² 4^m M^(-2m) ≤ 1` -/
theorem Adm.average_yy : 6 * (4 * (m : ℝ) + 1) ^ 2 * 4 ^ m * yy m b ^ 2 ≤ 1 := by
  have h₁ := h.mB_yy
  have h₂ : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  have h₃ : (4 : ℝ) ^ m ≤ BB b := by exact_mod_cast h.four_pow_le
  have h₄ : (4 : ℝ) ≤ BB b := by exact_mod_cast h.four_le
  have hy := h.yy_pos
  have h₅ : 0 ≤ (m : ℝ) * BB b * yy m b := by positivity
  -- `(m B y)² ≤ 1/64`
  have h₆ : ((m : ℝ) * BB b * yy m b) ^ 2 ≤ 1 / 64 := by nlinarith
  calc 6 * (4 * (m : ℝ) + 1) ^ 2 * 4 ^ m * yy m b ^ 2
      ≤ 6 * (5 * (m : ℝ)) ^ 2 * BB b * yy m b ^ 2 := by gcongr; linarith
    _ = 150 * m ^ 2 * yy m b ^ 2 * BB b := by ring
    _ ≤ 150 * m ^ 2 * yy m b ^ 2 * (BB b * (BB b / 4)) := by gcongr; nlinarith
    _ = 150 / 4 * ((m : ℝ) * BB b * yy m b) ^ 2 := by ring
    _ ≤ 1 := by linarith

theorem Adm.eps_le : eps m b ≤ yy m b := by
  rw [eps_eq]
  exact pow_le_of_le_one h.yy_pos.le (h.yy_le.trans (by norm_num)) (by norm_num)

theorem Adm.eps_le' : eps m b ≤ 1 / 32 := h.eps_le.trans h.yy_le

end Sizes

/-! ## The numbers `r_k` and the function `R` -/

section Factors
variable {β : ℝ} (hβ : 1 ≤ β)
include hβ

theorem ratio_nonneg : 0 ≤ (β - 1) / (β + 1) := div_nonneg (by linarith) (by linarith)

theorem ratio_lt_one : (β - 1) / (β + 1) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

theorem one_sub_ratio : 1 - (β - 1) / (β + 1) = 2 / (β + 1) := by
  have : β + 1 ≠ 0 := by linarith
  field_simp; ring

theorem one_add_ratio : 1 + (β - 1) / (β + 1) = 2 * β / (β + 1) := by
  have : β + 1 ≠ 0 := by linarith
  field_simp; ring

theorem inv_le_one_sub_ratio : 1 / β ≤ 1 - (β - 1) / (β + 1) := by
  rw [one_sub_ratio hβ, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

end Factors

omit [Fintype κ] in
theorem rr_nonneg {b : κ → ℕ} {k : κ} (hk : 1 ≤ b k) : 0 ≤ rr b k :=
  ratio_nonneg (by exact_mod_cast hk)

omit [Fintype κ] in
theorem rr_lt_one {b : κ → ℕ} {k : κ} (hk : 1 ≤ b k) : rr b k < 1 :=
  ratio_lt_one (by exact_mod_cast hk)

omit [Fintype κ] in
theorem rr_norm_le {b : κ → ℕ} {k : κ} (hk : 1 ≤ b k) : ‖(rr b k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rr_nonneg hk)]
  exact (rr_lt_one hk).le

omit [Fintype κ] in
theorem inv_le_one_sub_rr {b : κ → ℕ} {k : κ} (hk : 1 ≤ b k) : 1 / (b k : ℝ) ≤ 1 - rr b k :=
  inv_le_one_sub_ratio (by exact_mod_cast hk)

omit [Fintype κ] in
/-- The numbers `r_k` are at least `1 / (b_k b_l)` apart. -/
theorem rr_dist {b : κ → ℕ} {k l : κ} (hk : 2 ≤ b k) (hl : 2 ≤ b l) (hne : b k ≠ b l) :
    1 / ((b k : ℝ) * b l) ≤ |rr b k - rr b l| := by
  have hk' : (2 : ℝ) ≤ b k := by exact_mod_cast hk
  have hl' : (2 : ℝ) ≤ b l := by exact_mod_cast hl
  have h₁ : rr b k - rr b l = 2 * ((b k : ℝ) - b l) / ((b k + 1) * (b l + 1)) := by
    unfold rr
    have h1 : (b k : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (b l : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  -- distinct integers at least two: `(b_k + 1) (b_l + 1) ≤ 2 b_k b_l`
  have h₂ : ((b k : ℝ) + 1) * (b l + 1) ≤ 2 * (b k * b l) := by
    have h3 : (b k + 1) * (b l + 1) ≤ 2 * (b k * b l) := by
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast h3
  have h₃ : (1 : ℝ) ≤ |(b k : ℝ) - b l| := by
    have : (1 : ℤ) ≤ |(b k : ℤ) - b l| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
    exact_mod_cast this
  have hpos : (0 : ℝ) < (b k + 1) * (b l + 1) := by positivity
  rw [h₁, abs_div, abs_of_pos hpos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_div_iff₀ (by positivity) hpos]
  nlinarith [mul_pos (show (0 : ℝ) < b k by linarith) (show (0 : ℝ) < b l by linarith)]

section Circle
variable {z : ℂ} (hz : ‖z‖ = 1)
include hz

theorem norm_sub_real_ge {r : ℝ} (hr : 0 ≤ r) : 1 - r ≤ ‖z - (r : ℂ)‖ := by
  have := norm_sub_norm_le z (r : ℂ)
  rwa [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at this

theorem norm_sub_real_le {r : ℝ} (hr : 0 ≤ r) : ‖z - (r : ℂ)‖ ≤ 1 + r := by
  have := norm_sub_le z (r : ℂ)
  rwa [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at this

omit [Fintype κ] in
theorem norm_sub_rr_pos {b : κ → ℕ} {k : κ} (hk : 1 ≤ b k) : 0 < ‖z - (rr b k : ℂ)‖ :=
  lt_of_lt_of_le (sub_pos.mpr (rr_lt_one hk)) (norm_sub_real_ge hz (rr_nonneg hk))

theorem norm_RR (m : ℕ) (b : κ → ℕ) : ‖RR m b z‖ = ∏ k, ‖z - (rr b k : ℂ)‖ := by
  unfold RR
  rw [norm_mul, norm_inv, norm_pow, hz, one_pow, inv_one, one_mul, norm_prod]

theorem RR_norm_ge {m : ℕ} {b : κ → ℕ} (h : Adm m b) : 1 / (BB b : ℝ) ≤ ‖RR m b z‖ := by
  rw [norm_RR hz, BB, Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_le_prod (fun k _ => by positivity) fun k _ => ?_
  have hk : 1 ≤ b k := (by norm_num : 1 ≤ 2).trans (h.two_le k)
  rw [← one_div]
  exact (inv_le_one_sub_rr hk).trans (norm_sub_real_ge hz (rr_nonneg hk))

theorem RR_norm_le {m : ℕ} {b : κ → ℕ} (h : Adm m b) : ‖RR m b z‖ ≤ 4 ^ m := by
  rw [norm_RR hz]
  calc ∏ k, ‖z - (rr b k : ℂ)‖ ≤ ∏ _k : κ, (2 : ℝ) := by
        refine prod_le_prod (fun k _ => norm_nonneg _) fun k _ => ?_
        have hk : 1 ≤ b k := (by norm_num : 1 ≤ 2).trans (h.two_le k)
        have := rr_lt_one hk
        exact (norm_sub_real_le hz (rr_nonneg hk)).trans (by linarith)
    _ = 4 ^ m := by rw [prod_const, card_univ, h.card, pow_mul]; norm_num

theorem RR_norm_pos {m : ℕ} {b : κ → ℕ} (h : Adm m b) : 0 < ‖RR m b z‖ := by
  have h₁ : (0 : ℝ) < BB b := by have := h.four_le; exact_mod_cast (by omega : 0 < BB b)
  exact lt_of_lt_of_le (by positivity) (RR_norm_ge hz h)

/-- On the unit circle `conj (R z) = z^(-m) ∏ (1 - r_k z)`, equation (5) of the paper. -/
theorem conj_RR {m : ℕ} {b : κ → ℕ} (h : Fintype.card κ = 2 * m) :
    conj (RR m b z) = (z ^ m)⁻¹ * ∏ k, (1 - (rr b k : ℂ) * z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hc : conj z = z⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact conj_mul_self_of_norm hz)
  unfold RR
  rw [map_mul, map_inv₀, map_pow, map_prod, hc]
  have h₁ : ∀ k, conj (z - (rr b k : ℂ)) = z⁻¹ * (1 - (rr b k : ℂ) * z) := by
    intro k
    rw [map_sub, Complex.conj_ofReal, hc]
    field_simp
  simp_rw [h₁]
  rw [prod_mul_distrib, prod_const, card_univ, h, ← mul_assoc]
  congr 1
  rw [inv_pow, inv_inv, inv_pow, two_mul, pow_add, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero m hz0)]

end Circle

end HinfSimple
