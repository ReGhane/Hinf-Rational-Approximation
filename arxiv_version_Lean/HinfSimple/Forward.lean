import HinfSimple.Grid

/-!
# Step 3: a split gives a good approximation

* `hJ b J z` is the function `h_J` of the paper. Each `k` contributes a zero at `r_k` if `k ∈ J`
  and a pole at `1 / r_k` otherwise.
* `forward` is Proposition 7: if the products over `J` and over its complement agree, then
  `ε² h_J` approximates `G` with error at most `1 - ε³ / (2B)` on the unit circle.
-/

open Polynomial Finset
open scoped ComplexConjugate

namespace HinfSimple

/-! ## One factor -/

theorem norm_cast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = n + 1 := by
  have := Complex.norm_natCast (n + 1)
  push_cast at this
  exact this

theorem norm_cast_sub_one {n : ℕ} (hn : 1 ≤ n) : ‖(n : ℂ) - 1‖ = n - 1 := by
  have := Complex.norm_natCast (n - 1)
  push_cast [Nat.cast_sub hn] at this
  exact this

section Factor
variable {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
include hn

theorem num_ge (hz : ‖z‖ = 1) : 2 ≤ ‖((n : ℂ) + 1) * z - ((n : ℂ) - 1)‖ := by
  have := norm_sub_norm_le (((n : ℂ) + 1) * z) ((n : ℂ) - 1)
  rw [norm_mul, norm_cast_add_one, hz, norm_cast_sub_one hn] at this
  linarith

theorem num_le (hz : ‖z‖ = 1) : ‖((n : ℂ) + 1) * z - ((n : ℂ) - 1)‖ ≤ 2 * n := by
  have := norm_sub_le (((n : ℂ) + 1) * z) ((n : ℂ) - 1)
  rw [norm_mul, norm_cast_add_one, hz, norm_cast_sub_one hn] at this
  linarith

theorem den_ge (hz : ‖z‖ ≤ 1) : 2 ≤ ‖((n : ℂ) + 1) - ((n : ℂ) - 1) * z‖ := by
  have := norm_sub_norm_le ((n : ℂ) + 1) (((n : ℂ) - 1) * z)
  rw [norm_mul, norm_cast_add_one, norm_cast_sub_one hn] at this
  have h1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith [norm_nonneg z]

theorem den_le (hz : ‖z‖ ≤ 1) : ‖((n : ℂ) + 1) - ((n : ℂ) - 1) * z‖ ≤ 2 * n := by
  have := norm_sub_le ((n : ℂ) + 1) (((n : ℂ) - 1) * z)
  rw [norm_mul, norm_cast_add_one, norm_cast_sub_one hn] at this
  have h1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith [norm_nonneg z]

end Factor

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The factor of `h_J` that belongs to `k`, scaled so that its value at `z = 1` is one. -/
noncomputable def fac (b : κ → ℕ) (J : Finset κ) (k : κ) (z : ℂ) : ℂ :=
  if k ∈ J then (((b k : ℂ) + 1) * z - ((b k : ℂ) - 1)) / 2
  else 2 / (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z)

section Fac
variable {b : κ → ℕ} (J : Finset κ) {k : κ} (hk : 1 ≤ b k)
include hk

omit [Fintype κ] in
theorem fac_norm_le {z : ℂ} (hz : ‖z‖ = 1) : ‖fac b J k z‖ ≤ b k := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  unfold fac
  split_ifs
  · rw [norm_div, h2]
    have := num_le hk hz
    linarith
  · have h1 : (1 : ℝ) ≤ b k := by exact_mod_cast hk
    have h3 := den_ge hk hz.le
    rw [norm_div, h2]
    refine le_trans ?_ h1
    rw [div_le_one (by linarith)]
    exact h3

omit [Fintype κ] in
theorem fac_norm_ge {z : ℂ} (hz : ‖z‖ = 1) : 1 / (b k : ℝ) ≤ ‖fac b J k z‖ := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have h1 : (1 : ℝ) ≤ b k := by exact_mod_cast hk
  unfold fac
  split_ifs
  · rw [norm_div, h2]
    have h3 := num_ge hk hz
    have h4 : 1 / (b k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    linarith
  · have h3 := den_ge hk hz.le
    have h4 := den_le hk hz.le
    rw [norm_div, h2, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

omit [Fintype κ] in
theorem fac_lip {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖fac b J k z - fac b J k w‖ ≤ b k * ‖z - w‖ := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have h1 : (1 : ℝ) ≤ b k := by exact_mod_cast hk
  have h0 := norm_nonneg (z - w)
  unfold fac
  split_ifs
  · have h3 : (((b k : ℂ) + 1) * z - ((b k : ℂ) - 1)) / 2 -
        (((b k : ℂ) + 1) * w - ((b k : ℂ) - 1)) / 2 = ((b k : ℂ) + 1) / 2 * (z - w) := by ring
    rw [h3, norm_mul, norm_div, norm_cast_add_one, h2]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  · have h3 := den_ge hk hz.le
    have h4 := den_ge hk hw.le
    have h5 : ((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z ≠ 0 := norm_pos_iff.mp (by linarith)
    have h6 : ((b k : ℂ) + 1) - ((b k : ℂ) - 1) * w ≠ 0 := norm_pos_iff.mp (by linarith)
    have h7 : 2 / (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z) -
        2 / (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * w) =
        2 * (((b k : ℂ) - 1) * (z - w)) /
          ((((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z) * (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * w)) := by
      field_simp; ring
    rw [h7, norm_div, norm_mul, norm_mul, norm_mul, h2, norm_cast_sub_one hk,
      div_le_iff₀ (by positivity)]
    have h8 : (4 : ℝ) ≤ ‖((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z‖ *
        ‖((b k : ℂ) + 1) - ((b k : ℂ) - 1) * w‖ := by nlinarith
    have h9 : 0 ≤ (b k : ℝ) * ‖z - w‖ := by positivity
    calc 2 * (((b k : ℝ) - 1) * ‖z - w‖) ≤ (b k * ‖z - w‖) * 4 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 h9

omit [Fintype κ] in
/-- On the unit circle every factor is a positive multiple of `z - r_k`, or of `(z - r_k) / z`. -/
theorem fac_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, 0 < t ∧ fac b J k z = t * (z - (rr b k : ℂ)) * (if k ∈ J then 1 else z⁻¹) := by
  have h1 : (1 : ℝ) ≤ b k := by exact_mod_cast hk
  have hr : (rr b k : ℂ) = ((b k : ℂ) - 1) / ((b k : ℂ) + 1) := by unfold rr; push_cast; rfl
  have hb : (b k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (b k))
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  unfold fac
  split_ifs
  · refine ⟨((b k : ℝ) + 1) / 2, by linarith, ?_⟩
    rw [hr]; push_cast; field_simp
  · set d := z - (rr b k : ℂ) with hd
    have hdpos : 0 < ‖d‖ := norm_sub_rr_pos hz hk
    have hd0 : d ≠ 0 := norm_pos_iff.mp hdpos
    have hdc : conj d ≠ 0 := by rwa [Ne, map_eq_zero]
    have hdd : (‖d‖ : ℂ) ^ 2 = d * conj d := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    refine ⟨2 / (((b k : ℝ) + 1) * ‖d‖ ^ 2), by positivity, ?_⟩
    have hE : ((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z = ((b k : ℂ) + 1) * (z * conj d) := by
      have hc := conj_mul_self_of_norm hz
      rw [hd, map_sub, Complex.conj_ofReal, mul_sub, hc, hr]
      field_simp
    rw [hE]
    push_cast
    rw [hdd]
    field_simp

end Fac

/-! ## The function `h_J` -/

/-- The function `h_J` of the paper. -/
noncomputable def hJ (b : κ → ℕ) (J : Finset κ) (z : ℂ) : ℂ := ∏ k, fac b J k z

theorem hJ_split (b : κ → ℕ) (J : Finset κ) (z : ℂ) :
    hJ b J z = (∏ k ∈ J, (((b k : ℂ) + 1) * z - ((b k : ℂ) - 1)) / 2) *
      ∏ k ∈ Jᶜ, 2 / (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * z) := by
  unfold hJ
  rw [← prod_mul_prod_compl J]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [fac, if_pos hk]
  · exact prod_congr rfl fun k hk => by rw [fac, if_neg (mem_compl.mp hk)]

/-- A product of bounded Lipschitz functions is Lipschitz. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℂ)
    (c : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (hf : ∀ i ∈ s, ‖f i‖ ≤ c i) (hg : ∀ i ∈ s, ‖g i‖ ≤ c i)
    (h : ∀ i ∈ s, ‖f i - g i‖ ≤ c i * d) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card * (∏ i ∈ s, c i) * d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => h i (mem_insert_of_mem hi))
    have hfa := hf a (mem_insert_self a s)
    have hga := hg a (mem_insert_self a s)
    have hda := h a (mem_insert_self a s)
    have hca : 0 ≤ c a := (norm_nonneg _).trans hfa
    have hP : ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, c i := by
      rw [norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hf i (mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, c i := (norm_nonneg _).trans hP
    rw [prod_insert ha, prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have h1 : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ + ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖
        ≤ (c a * d) * (∏ i ∈ s, c i) + c a * (s.card * (∏ i ∈ s, c i) * d) :=
          add_le_add (mul_le_mul hda hP (norm_nonneg _) (by positivity))
            (mul_le_mul hga ih' (norm_nonneg _) hca)
      _ = ((s.card + 1 : ℕ) : ℝ) * (c a * ∏ i ∈ s, c i) * d := by push_cast; ring

section HJ
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b) (J : Finset κ)
include h

omit [DecidableEq κ] in
theorem Adm.pos (k : κ) : 1 ≤ b k := (by norm_num : 1 ≤ 2).trans (h.two_le k)

theorem hJ_norm_le {z : ℂ} (hz : ‖z‖ = 1) : ‖hJ b J z‖ ≤ BB b := by
  unfold hJ BB
  rw [norm_prod, Nat.cast_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => fac_norm_le J (h.pos k) hz

theorem hJ_norm_ge {z : ℂ} (hz : ‖z‖ = 1) : 1 / (BB b : ℝ) ≤ ‖hJ b J z‖ := by
  unfold hJ BB
  rw [norm_prod, Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_le_prod (fun _ _ => by positivity) fun k _ => ?_
  rw [← one_div]
  exact fac_norm_ge J (h.pos k) hz

theorem hJ_lip {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖hJ b J z - hJ b J w‖ ≤ 2 * m * BB b * ‖z - w‖ := by
  have := norm_prod_sub_prod_le univ (fun k => fac b J k z) (fun k => fac b J k w)
    (fun k => (b k : ℝ)) (norm_nonneg (z - w)) (fun k _ => fac_norm_le J (h.pos k) hz)
    (fun k _ => fac_norm_le J (h.pos k) hw) (fun k _ => fac_lip J (h.pos k) hz hw)
  rw [card_univ, h.card, ← Nat.cast_prod] at this
  push_cast at this
  unfold hJ BB
  push_cast
  exact this

/-- On the unit circle `h_J` is a positive multiple of `R`, whatever `J` is. -/
theorem hJ_phase (hJ' : J.card = m) {z : ℂ} (hz : ‖z‖ = 1) :
    hJ b J z = (‖hJ b J z‖ : ℂ) * (RR m b z / (‖RR m b z‖ : ℂ)) := by
  have hc : Jᶜ.card = m := by rw [card_compl, h.card, hJ']; omega
  choose t ht0 ht using fun k => fac_phase J (h.pos k) hz
  have h₁ : hJ b J z = ((∏ k, t k : ℝ) : ℂ) * RR m b z := by
    unfold hJ RR
    simp_rw [ht]
    rw [prod_mul_distrib, prod_mul_distrib]
    have h₂ : ∏ k, (if k ∈ J then (1 : ℂ) else z⁻¹) = (z ^ m)⁻¹ := by
      rw [← prod_mul_prod_compl J, prod_congr rfl (fun k hk => if_pos hk),
        prod_congr rfl (fun k hk => if_neg (mem_compl.mp hk)), prod_const_one, one_mul, prod_const,
        hc, inv_pow]
    rw [h₂]
    push_cast
    ring
  have hT : 0 < ∏ k, t k := prod_pos fun k _ => ht0 k
  have hR := RR_norm_pos hz h
  have h₃ : ‖hJ b J z‖ = (∏ k, t k) * ‖RR m b z‖ := by
    rw [h₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hR' : (‖RR m b z‖ : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [h₃]
  conv_lhs => rw [h₁]
  push_cast
  field_simp

theorem hJ_sgn (hJ' : J.card = m) (hs : ∏ k ∈ J, b k = ∏ k ∈ Jᶜ, b k) (s : Bool) :
    hJ b J (sgn s) = (sgn s : ℂ) ^ m := by
  have hb0 : ∀ k, (b k : ℂ) ≠ 0 := fun k => by exact_mod_cast (by have := h.pos k; omega : b k ≠ 0)
  rw [hJ_split]
  rcases sgn_cases s with hh | hh <;> rw [hh]
  · rw [one_pow, prod_eq_one (fun k _ => by ring), prod_eq_one (fun k _ => by
      rw [mul_one, show (b k : ℂ) + 1 - (b k - 1) = 2 by ring]; norm_num), one_mul]
  · have h₁ : ∀ k, (((b k : ℂ) + 1) * -1 - ((b k : ℂ) - 1)) / 2 = -1 * b k := fun k => by ring
    have h₂ : ∀ k, 2 / (((b k : ℂ) + 1) - ((b k : ℂ) - 1) * -1) = (b k : ℂ)⁻¹ := fun k => by
      have := hb0 k
      rw [show (b k : ℂ) + 1 - (b k - 1) * -1 = 2 * b k by ring]
      field_simp
    simp_rw [h₁, h₂]
    rw [prod_mul_distrib, prod_const, hJ', prod_inv_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hs,
      mul_assoc, mul_inv_cancel₀, mul_one]
    rw [Nat.cast_prod]
    exact prod_ne_zero_iff.mpr fun k _ => hb0 k

end HJ

/-! ## Proposition 7 -/

/-- The Cauchy-Schwarz step. -/
theorem two_term_bound {K a c : ℂ} {s : ℝ} (hs : 0 ≤ s) (hK : ‖K‖ ^ 2 + ‖1 - K‖ ^ 2 ≤ 1)
    (hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 ≤ s ^ 2) : ‖K * a - (1 - K) * c‖ ≤ s := by
  have h₁ : ‖K * a - (1 - K) * c‖ ≤ ‖K‖ * ‖a‖ + ‖1 - K‖ * ‖c‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  refine h₁.trans (le_of_sq_le_sq ?_ hs)
  calc (‖K‖ * ‖a‖ + ‖1 - K‖ * ‖c‖) ^ 2
      ≤ (‖K‖ ^ 2 + ‖1 - K‖ ^ 2) * (‖a‖ ^ 2 + ‖c‖ ^ 2) := by
        nlinarith [sq_nonneg (‖K‖ * ‖c‖ - ‖1 - K‖ * ‖a‖)]
    _ ≤ 1 * (‖a‖ ^ 2 + ‖c‖ ^ 2) := by gcongr
    _ ≤ s ^ 2 := by linarith

section Forward
variable {m : ℕ} {b : κ → ℕ} (h : Adm m b) {J : Finset κ} (hJ' : J.card = m)
  (hs : ∏ k ∈ J, b k = ∏ k ∈ Jᶜ, b k)
include h hJ' hs

/-- The estimate at the grid points, equation (10) of the paper. -/
theorem at_grid (i : Grid m) :
    ‖value m b i - (eps m b : ℂ) ^ 2 * hJ b J (point m (eps m b) i)‖ ^ 2
      ≤ 1 - 3 * eps m b ^ 3 / BB b := by
  set ε := eps m b with hεdef
  set B : ℝ := (BB b : ℝ) with hBdef
  have hε : 0 < ε := h.eps_pos
  have hε1 : ε ≤ 1 / 1000 := h.eps_lt
  have hB : 4 ≤ B := h.B_ge
  have hB0 : 0 < B := by linarith
  have hB3 : ε * B ^ 3 ≤ 1 / 1000 := h.eps_B3
  have hmB : ε * (m * B) ≤ 1 / 1000 := h.eps_mB
  have hε3 : 0 < ε ^ 3 := by positivity
  rcases i with j | ⟨s, t⟩
  · -- a solution of `z^(4m+2) = -1`
    obtain ⟨s, hs1, _, hv⟩ := value_root (b := b) j
    have hp := root_norm m j
    have hR := RR_norm_pos hp h
    set t := ‖hJ b J (root m j)‖ with ht
    have ht1 : 1 / B ≤ t := hJ_norm_ge h J hp
    have ht2 : t ≤ B := hJ_norm_le h J hp
    have hu : ‖RR m b (root m j) / (‖RR m b (root m j)‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hR.ne']
    have h₁ : value m b (.inl j) - (ε : ℂ) ^ 2 * hJ b J (point m ε (.inl j)) =
        (((2 * ε - ε ^ 2 * t : ℝ) : ℂ) + (((1 - 2 * ε ^ 2) * s : ℝ) : ℂ) * Complex.I) *
          (RR m b (root m j) / (‖RR m b (root m j)‖ : ℂ)) := by
      change value m b (.inl j) - (ε : ℂ) ^ 2 * hJ b J (root m j) = _
      rw [hv, hJ_phase h J hJ' hp, ← ht]
      push_cast
      ring
    rw [h₁, norm_mul, hu, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have h₂ : (2 * ε - ε ^ 2 * t) ^ 2 + ((1 - 2 * ε ^ 2) * s) ^ 2 =
        1 + 4 * ε ^ 4 - 4 * ε ^ 3 * t + ε ^ 4 * t ^ 2 := by
      rw [mul_pow, hs2]; ring
    have h₃ : t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
    have h₄ : ε * (4 + B ^ 2) ≤ 1 / B := by
      rw [le_div_iff₀ hB0]
      have : (4 + B ^ 2) * B ≤ 2 * B ^ 3 := by nlinarith [mul_pos hB0 hB0]
      nlinarith
    rw [h₂]
    have h₅ : 3 * ε ^ 3 / B = 3 * ε ^ 3 * (1 / B) := by ring
    rw [h₅]
    have h₆ : ε ^ 4 * t ^ 2 ≤ ε ^ 4 * B ^ 2 := by gcongr
    have h₇ : ε ^ 3 * (1 / B) ≤ ε ^ 3 * t := by gcongr
    have h₈ : ε ^ 3 * (ε * (4 + B ^ 2)) ≤ ε ^ 3 * (1 / B) := by gcongr
    nlinarith
  · -- the points at and next to `1` and `-1`
    have hm1 : ‖(sgn s : ℂ) ^ m‖ = 1 := by rw [norm_pow, sgn_norm, one_pow]
    have h3B : 3 * ε ^ 3 / B ≤ 3 / 4 * ε ^ 3 := by
      rw [div_le_iff₀ hB0]; nlinarith
    have hε3' : ε ^ 3 ≤ 1 / 4 := by
      calc ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
        _ ≤ 1 / 4 := by linarith
    -- it is enough to bound the distance by `1 - ε³/2`
    suffices hh : ‖value m b (.inr (s, t)) - (ε : ℂ) ^ 2 * hJ b J (point m ε (.inr (s, t)))‖
        ≤ 1 - ε ^ 3 / 2 by
      calc _ ≤ (1 - ε ^ 3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
        _ ≤ _ := by nlinarith
    have hsg := hJ_sgn h J hJ' hs s
    by_cases ht : t = 1
    · subst ht
      rw [point_center, hsg]
      have : value m b (.inr (s, 1)) - (ε : ℂ) ^ 2 * (sgn s : ℂ) ^ m =
          (sgn s : ℂ) ^ m * ((1 - ε ^ 3 : ℝ) : ℂ) := by
        rw [value_center, ← hεdef]; push_cast; ring
      rw [this, norm_mul, hm1, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    · have hp1 : ‖(sgn s : ℂ)‖ = 1 := sgn_norm s
      have hp2 := point_norm m ε (.inr (s, t))
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hd := hJ_lip h J hp2 hp1
      rw [hsg] at hd
      have hn := point_near (m := m) hε2 s t
      have he : ‖hJ b J (point m ε (.inr (s, t))) - (sgn s : ℂ) ^ m‖ ≤ 4 * (m * B) * ε ^ 2 := by
        refine hd.trans ?_
        calc 2 * (m : ℝ) * BB b * ‖point m ε (.inr (s, t)) - sgn s‖
            ≤ 2 * (m : ℝ) * BB b * (2 * ε ^ 2) := by gcongr
          _ = 4 * (m * B) * ε ^ 2 := by rw [hBdef]; ring
      have h₁ : value m b (.inr (s, t)) - (ε : ℂ) ^ 2 * hJ b J (point m ε (.inr (s, t))) =
          (sgn s : ℂ) ^ m * ((-(1 - ε ^ 3) : ℝ) : ℂ) -
          (ε : ℂ) ^ 2 * (hJ b J (point m ε (.inr (s, t))) - (sgn s : ℂ) ^ m) := by
        rw [value_side s ht, ← hεdef]; push_cast; ring
      rw [h₁]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hm1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε]
      have h₂ : ε ^ 2 * ‖hJ b J (point m ε (.inr (s, t))) - (sgn s : ℂ) ^ m‖ ≤ ε ^ 3 / 2 := by
        calc ε ^ 2 * ‖hJ b J (point m ε (.inr (s, t))) - (sgn s : ℂ) ^ m‖
            ≤ ε ^ 2 * (4 * (m * B) * ε ^ 2) := by gcongr
          _ = ε ^ 3 * (4 * (ε * (m * B))) := by ring
          _ ≤ ε ^ 3 * (1 / 2) := by gcongr; linarith
          _ = ε ^ 3 / 2 := by ring
      linarith

/-- Proposition 7: if the products over `J` and its complement agree, then `ε² h_J`
approximates `G` on the unit circle with error at most `1 - ε³ / (2B)`. -/
theorem forward {cc dd : Grid m → ℂ} (hCD : Approx m b cc dd) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖GG (eps m b) cc dd z - (eps m b : ℂ) ^ 2 * hJ b J z‖ ≤ 1 - eps m b ^ 3 / (2 * BB b) := by
  set ε := eps m b with hεdef
  set B : ℝ := (BB b : ℝ) with hBdef
  have hε : 0 < ε := h.eps_pos
  have hε1 : ε ≤ 1 / 1000 := h.eps_lt
  have hB : 4 ≤ B := h.B_ge
  have hB0 : 0 < B := by linarith
  have hB3 : ε * B ^ 3 ≤ 1 / 1000 := h.eps_B3
  have hmB2 : ε * (m * B ^ 2) ≤ 1 / 1000 := h.eps_mB2
  have hεB : ε * B ≤ 1 / 1000 := h.eps_B
  haveI : Nonempty (Grid m) := ⟨.inr (true, 1)⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Grid m => ‖z - point m ε i‖)
  set p := point m ε i with hpdef
  have hp : ‖p‖ = 1 := point_norm m ε i
  set K := peak ε p z with hK
  have hw := conj_mul_norm hp hz
  have hρ : (0 : ℝ) < ε ^ 8 := by positivity
  have hK2 : ‖K‖ ^ 2 + ‖1 - K‖ ^ 2 ≤ 1 := by
    have := kernel_sq hρ hw
    push_cast at this
    exact this
  -- `|K| |z - p| ≤ ε^8`
  have hKd : ‖K‖ * ‖p - z‖ ≤ ε ^ 8 := by
    have h1 := kernel_den_ge_dist hρ hw
    have h2 := kernel_den_ge hρ hw
    push_cast at h1 h2
    rw [conj_mul_dist hp] at h1
    rw [hK, peak, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      norm_sub_rev p z, div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le hρ h2)]
    exact mul_le_mul_of_nonneg_left h1 hρ.le
  have e₁ : GG ε cc dd z - (ε : ℂ) ^ 2 * hJ b J z =
      (K * (value m b i - (ε : ℂ) ^ 2 * hJ b J p) - (1 - K) * ((ε : ℂ) ^ 2 * hJ b J z)) +
      K * ((ε : ℂ) ^ 2 * (hJ b J p - hJ b J z)) + (GG ε cc dd z - value m b i * K) := by ring
  have hε2n : ‖(ε : ℂ) ^ 2‖ = ε ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  -- the first two terms, by Cauchy-Schwarz
  have b₁ : ‖K * (value m b i - (ε : ℂ) ^ 2 * hJ b J p) - (1 - K) * ((ε : ℂ) ^ 2 * hJ b J z)‖
      ≤ 1 - ε ^ 3 / B := by
    have hq : ε ^ 3 / B ≤ 1 := by
      rw [div_le_one hB0]
      calc ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)
        _ ≤ B := by linarith
    refine two_term_bound (by linarith) hK2 ?_
    have h1 := at_grid h hJ' hs i
    have h2 : ‖(ε : ℂ) ^ 2 * hJ b J z‖ ^ 2 ≤ ε ^ 4 * B ^ 2 := by
      rw [norm_mul, hε2n, mul_pow, ← pow_mul]
      have := pow_le_pow_left₀ (norm_nonneg _) (hJ_norm_le h J hz) 2
      gcongr
    have h3 : ε ^ 4 * B ^ 2 ≤ ε ^ 3 / B := by
      rw [le_div_iff₀ hB0]
      calc ε ^ 4 * B ^ 2 * B = ε ^ 3 * (ε * B ^ 3) := by ring
        _ ≤ ε ^ 3 * 1 := by gcongr; linarith
        _ = ε ^ 3 := mul_one _
    have h4 : 3 * ε ^ 3 / B = 3 * (ε ^ 3 / B) := by ring
    rw [← hεdef, ← hpdef, h4] at h1
    nlinarith [sq_nonneg (ε ^ 3 / B)]
  -- the change of `h_J` near the grid point
  have b₂ : ‖K * ((ε : ℂ) ^ 2 * (hJ b J p - hJ b J z))‖ ≤ 2 * (m * B) * ε ^ 10 := by
    rw [norm_mul, norm_mul, hε2n]
    have h1 := hJ_lip h J hp hz
    calc ‖K‖ * (ε ^ 2 * ‖hJ b J p - hJ b J z‖)
        ≤ ‖K‖ * (ε ^ 2 * (2 * m * BB b * ‖p - z‖)) := by gcongr
      _ = 2 * (m * B) * ε ^ 2 * (‖K‖ * ‖p - z‖) := by rw [hBdef]; ring
      _ ≤ 2 * (m * B) * ε ^ 2 * ε ^ 8 := by gcongr
      _ = 2 * (m * B) * ε ^ 10 := by ring
  have b₃ := G_near h hCD hz i hi
  rw [← hεdef, ← hpdef, ← hK] at b₃
  have b₄ : 2 * (m * B) * ε ^ 10 + ε ^ 5 ≤ ε ^ 3 / (2 * B) := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    have h2 : 0 ≤ ε * (m * B ^ 2) := by positivity
    calc (2 * (m * B) * ε ^ 10 + ε ^ 5) * (2 * B)
        = ε ^ 3 * (4 * (ε * (m * B ^ 2)) * ε ^ 6 + 2 * (ε * B) * ε) := by ring
      _ ≤ ε ^ 3 * 1 := by
          gcongr
          have h3 : 4 * (ε * (m * B ^ 2)) * ε ^ 6 ≤ 4 * (ε * (m * B ^ 2)) * 1 := by gcongr
          have h4 : 2 * (ε * B) * ε ≤ 2 * (ε * B) * 1 := by gcongr; linarith
          linarith
      _ = ε ^ 3 := mul_one _
  have b₅ : ε ^ 3 / B = 2 * (ε ^ 3 / (2 * B)) := by field_simp
  rw [e₁]
  refine (norm_add₃_le).trans ?_
  linarith

end Forward

end HinfSimple
