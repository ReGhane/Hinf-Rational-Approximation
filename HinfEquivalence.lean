import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Product Partition and scalar H∞ rational approximation

Lean 4.24.0, mathlib v4.24.0. In a matching mathlib project run
    lake env lean -DwarningAsError=true HinfEquivalence.lean

## Where to start

* Hinf.eventual_equivalence proves both implications for every sufficiently
  large precision k. The input is a list of positive integers. The fixed
  formula Hinf.approximationTarget uses ε = 2⁻ᵏ and gives degree 16m+24.
* Hinf.polynomial_precision_tests uses the explicit k = 1200mL³, where L
  counts input bits and separators. It proves the degree and stability, the
  forward direction and the extraction of finite tests from every fit.
* Hinf.polynomial_precision_equivalence additionally assumes Hinf.FiniteGap
  at the prescribed tolerance. The companion file HinfQuantitative.lean
  proves this implication as Hinf.finite_gap.

Hinf.Fits permits complex stable models of degree ≤ m with error ≤ 1.
Hinf.StrictFit requires rational coefficients, exact reduced degree m, and
uniform error ≤ 1 − ε³/2. Both are boundary tests on the full unit circle.

The compactness proof gives no effective lower bound for its tolerance.
HinfQuantitative.lean supplies the explicit gap and encoding estimates.
See Audit.lean for the dependency checks on the final theorems.
-/

/-! ## Elementary factors and endpoint identities -/

section
open scoped ComplexConjugate
namespace Hinf

noncomputable section

/-- The parameter in the open disk attached to a weight. -/
def shift (a : ℝ) : ℝ := (a - 1) / (a + 1)

def F (a : ℝ) (z : ℂ) : ℂ := (z - shift a) / (1 - shift a)

def B (a : ℝ) (z : ℂ) : ℂ := z * (1 - shift a) / (1 - shift a * z)

theorem shift_range {a : ℝ} (ha : 1 ≤ a) : 0 ≤ shift a ∧ shift a < 1 := by
  have h : 0 < a + 1 := by linarith
  unfold shift
  exact ⟨div_nonneg (by linarith) h.le, (div_lt_iff₀ h).mpr (by linarith)⟩

theorem factor_endpoints {a : ℝ} (ha : 1 ≤ a) :
    F a 1 = 1 ∧ B a 1 = 1 ∧ F a (-1) = -(a : ℂ) ∧ B a (-1) = -(1 / (a : ℂ)) := by
  have h₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h₁ : (1 : ℂ) - shift a ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.mpr (shift_range ha).2).ne'
  have hr : 1 + shift a = a * (1 - shift a) := by
    have h : (a + 1) ≠ 0 := by linarith
    unfold shift
    field_simp
    ring
  have h₂ : (1 : ℂ) + shift a = (a : ℂ) * (1 - shift a) := by
    exact_mod_cast hr
  unfold F B
  refine ⟨div_self h₁, ?_, ?_, ?_⟩
  · rw [one_mul, mul_one, div_self h₁]
  · rw [div_eq_iff h₁, neg_mul, ← h₂]
    ring
  · rw [mul_neg_one, sub_neg_eq_add, h₂, div_eq_iff (mul_ne_zero h₀ h₁)]
    field_simp

/-- Both factors have the same phase on the circle. -/
theorem factor_phase {a : ℝ} (ha : 1 ≤ a) {z : ℂ} (hz : ‖z‖ = 1) :
    F a z / B a z = ((‖z - shift a‖ ^ 2 / (1 - shift a) ^ 2 : ℝ) : ℂ) ∧
      0 < ‖z - (shift a : ℂ)‖ ^ 2 / (1 - shift a) ^ 2 := by
  obtain ⟨ht, hlt⟩ := shift_range ha
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hf : z - (shift a : ℂ) ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hz
    exact hlt.ne hz
  have hc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he : (1 : ℂ) - shift a * z = z * conj (z - shift a) := by
    rw [map_sub, Complex.conj_ofReal, mul_sub, hc, mul_comm z]
  constructor
  · rw [F, B, div_div_eq_mul_div, he, div_mul_eq_mul_div, div_div]
    rw [Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_pow]
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    conv_rhs => rw [← mul_div_mul_right _ _ hz₀]
    ring
  · exact div_pos (pow_pos (norm_pos_iff.mpr hf) 2) (pow_pos (sub_pos.mpr hlt) 2)

/-- Candidate formed by assigning numerator factors to I, the other factors to its complement. -/
def splitModel {m : ℕ} (a : Fin m → ℝ) (I : Finset (Fin m)) (z : ℂ) : ℂ :=
  (∏ i ∈ I, F (a i) z) * (∏ i ∈ Iᶜ, B (a i) z)

theorem model_endpoints {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (I : Finset (Fin m)) :
    splitModel a I 1 = 1 ∧
    splitModel a I (-1) = (-1 : ℂ)^m *
      (↑((∏ i ∈ I, a i) / ∏ i ∈ Iᶜ, a i) : ℂ) := by
  have f1 (i : Fin m) := (factor_endpoints (ha i)).1
  have b1 (i : Fin m) := (factor_endpoints (ha i)).2.1
  have fm (i : Fin m) : F (a i) (-1) = (-1 : ℂ) * (a i : ℂ) := by
    rw [(factor_endpoints (ha i)).2.2.1, neg_one_mul]
  have bm (i : Fin m) : B (a i) (-1) = (-1 : ℂ) * (1 / (a i : ℂ)) := by
    rw [(factor_endpoints (ha i)).2.2.2, neg_one_mul]
  constructor
  · simp [splitModel, f1, b1]
  · simp only [splitModel, fm, bm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_div_distrib, Complex.ofReal_div, Complex.ofReal_prod]
    have hc : I.card + Iᶜ.card = m := by simp
    conv_rhs => lhs; rw [← hc, pow_add]
    ring

/-- The endpoint test is exactly the equal-product condition. -/
theorem endpoint_iff_split {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (I : Finset (Fin m)) :
    splitModel a I (-1) = (-1 : ℂ)^m ↔ (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i := by
  have hp : (∏ i ∈ Iᶜ, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    linarith [ha i]
  rw [(model_endpoints ha I).2, mul_eq_left₀ (by simp), ← Complex.ofReal_one,
    Complex.ofReal_inj, div_eq_one_iff_eq hp]

end
end Hinf
end

/-! ## Products of controlled factors -/

section
namespace Hinf

/-- A product of bounded factors varies by at most the sum of the
individual relative error bounds times the common product bound. -/
theorem prod_bounds {ι : Type} (I : Finset ι) (f g : ι → ℂ) (a : ι → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hf : ∀ i, ‖f i‖ ≤ a i) (hg : ∀ i, ‖g i‖ ≤ a i)
    (hvar : ∀ i, ‖f i - g i‖ ≤ a i * r) :
    ‖∏ i ∈ I, f i‖ ≤ ∏ i ∈ I, a i ∧
    ‖(∏ i ∈ I, f i) - (∏ i ∈ I, g i)‖ ≤ (I.card : ℝ) * (∏ i ∈ I, a i) * r := by
  classical
  have ha (i : ι) : 0 ≤ a i := (norm_nonneg _).trans (hf i)
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    obtain ⟨hJ, hvJ⟩ := ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [norm_mul]
      exact mul_le_mul (hf i) hJ (norm_nonneg _) (ha i)
    · have hsplit : f i * (∏ j ∈ J, f j) - g i * (∏ j ∈ J, g j) =
          (f i - g i) * (∏ j ∈ J, f j) +
          g i * ((∏ j ∈ J, f j) - (∏ j ∈ J, g j)) := by ring
      rw [hsplit]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      calc
        _ ≤ a i * r * (∏ j ∈ J, a j) +
            a i * ((J.card : ℝ) * (∏ j ∈ J, a j) * r) :=
          add_le_add
            (mul_le_mul (hvar i) hJ (norm_nonneg _) (mul_nonneg (ha i) hr))
            (mul_le_mul (hg i) hvJ (norm_nonneg _) (ha i))
        _ = _ := by ring

end Hinf
end

/-! ## The segments and the split model -/

section
namespace Hinf
noncomputable section

def weight {m : ℕ} (a : Fin m → ℝ) := ∏ i, (a i + 1)

def chosen {m : ℕ} (a : Fin m → ℝ) (I : Finset (Fin m)) (z : ℂ) (i : Fin m) : ℂ :=
  if i ∈ I then F (a i) z else B (a i) z

lemma split_prod {m : ℕ} (a : Fin m → ℝ) (I : Finset (Fin m)) (z : ℂ) :
    splitModel a I z = ∏ i, chosen a I z i := by
  have e₁ : {i ∈ (Finset.univ : Finset (Fin m)) | i ∈ I} = I := by ext; simp
  have e₂ : {i ∈ (Finset.univ : Finset (Fin m)) | i ∉ I} = Iᶜ := by ext; simp
  unfold chosen
  rw [Finset.prod_ite, e₁, e₂]
  rfl

def siteSet {m : ℕ} (a : Fin m → ℝ) (p v : ℂ) : Prop :=
  if p = 1 ∨ p = -1 then v = p^m
  else ∃ t : ℝ, 1 ≤ t * (weight a)^2 ∧ t ≤ (weight a)^2 ∧
    v = (t:ℂ) * ∏ i, (p - (shift (a i) : ℂ))

/-- Multiplying the individual positive scale factors preserves the segment bounds. -/
theorem aggregate {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (f : Fin m → ℂ) (p : ℂ)
    (hs : ∀ i, ∃ t : ℝ, 1 ≤ t * (a i+1)^2 ∧ t ≤ (a i+1)^2 ∧
      f i = (t:ℂ) * (p - (shift (a i) : ℂ))) :
    ∃ t : ℝ, 1 ≤ t * (weight a)^2 ∧ t ≤ (weight a)^2 ∧
      (∏ i, f i) = (t:ℂ) * ∏ i, (p - (shift (a i) : ℂ)) := by
  choose t ht using hs
  refine ⟨∏ i, t i, ?_, ?_, ?_⟩
  · unfold weight
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ))
      (g := fun i => t i * (a i+1)^2) (fun _ _ => zero_le_one) (fun i _ => (ht i).1)
    simpa using h
  · unfold weight
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod _ (fun i _ => (ht i).2.1)
    intro i _
    have hpos : 0 < (a i+1)^2 := pow_pos (by linarith [ha i]) _
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact zero_le_one.trans (ht i).1) hpos
  · rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (ht i).2.2

end
end Hinf
end

/-! ## The elementary segment bounds -/

section
/-! A uniform radial segment for either factor on the circle. -/
namespace Hinf
noncomputable section

theorem single_segment {a : ℝ} (ha : 1 ≤ a) {z : ℂ} (hz : ‖z‖ = 1) (v : ℂ)
    (hv : v = F a z ∨ v = B a z) :
    ∃ t : ℝ, 1 ≤ t * (a + 1)^2 ∧ t ≤ (a + 1)^2 ∧ v = (t : ℂ) * (z - (shift a : ℂ)) := by
  obtain ⟨ht, hlt⟩ := shift_range ha
  let d := 1 - shift a
  let r := ‖z - (shift a : ℂ)‖
  have hd : 0 < d := sub_pos.mpr hlt
  have hd1 : d ≤ 1 := sub_le_self _ ht
  have hd2 : d * (a + 1) = 2 := by
    have hne : a + 1 ≠ 0 := by linarith
    dsimp [d, shift]
    field_simp
    ring
  have hbd : 4 ≤ d * (a + 1)^2 := by
    rw [sq, ← mul_assoc, hd2]
    linarith
  have htop : 1 / d ≤ (a + 1)^2 := by
    rw [div_le_iff₀ hd, mul_comm]
    linarith
  rcases hv with rfl | rfl
  · refine ⟨1 / d, ?_, htop, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith
    · rw [F, Complex.ofReal_div, Complex.ofReal_one, show (d : ℂ) = 1 - shift a by
        simp [d]]
      ring
  · have hr : d ≤ r := by
      have h := norm_sub_norm_le z (shift a : ℂ)
      rw [hz, Complex.norm_of_nonneg ht] at h
      exact h
    have hr0 : 0 < r := hd.trans_le hr
    have hr2 : r ≤ 2 := by
      have h := norm_sub_le z (shift a : ℂ)
      rw [hz, Complex.norm_of_nonneg ht] at h
      exact h.trans (by linarith)
    refine ⟨d / r^2, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr0 2)]
      nlinarith
    · apply le_trans _ htop
      rw [div_le_div_iff₀ (pow_pos hr0 2) hd]
      nlinarith
    · obtain ⟨hphase, hpos⟩ := factor_phase ha hz
      have hn : ((r ^ 2 / d ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hB : B a z ≠ 0 := by
        intro he
        rw [he, div_zero] at hphase
        exact hn hphase.symm
      rw [div_eq_iff hB] at hphase
      change F a z = ((r ^ 2 / d ^ 2 : ℝ) : ℂ) * B a z at hphase
      apply mul_left_cancel₀ hn
      rw [← hphase, ← mul_assoc, ← Complex.ofReal_mul]
      have he : (r^2 / d^2) * (d / r^2) = 1 / d := by
        field_simp
      rw [he, F, Complex.ofReal_div, Complex.ofReal_one,
        show (d : ℂ) = 1 - shift a by simp [d]]
      ring

end
end Hinf
end

/-! ## Stability and variation -/

section
namespace Hinf

private theorem shift_coe_norm {a : ℝ} (ha : 1 ≤ a) :
    ‖(shift a : ℂ)‖ = shift a := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shift_range ha).1]

private theorem shift_gap_norm {a : ℝ} (ha : 1 ≤ a) :
    ‖1 - (shift a : ℂ)‖ = 1 - shift a := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (shift_range ha).2)]

private theorem shift_gap_mul {a : ℝ} (ha : 1 ≤ a) :
    (a + 1) * (1 - shift a) = 2 := by
  have ha' : a + 1 ≠ 0 := by linarith
  unfold shift
  field_simp
  ring

theorem B_den_bound {a : ℝ} (ha : 1 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - shift a ≤ ‖1 - (shift a : ℂ) * z‖ := by
  refine le_trans ?_ (norm_sub_norm_le 1 ((shift a : ℂ) * z))
  rw [norm_one, norm_mul, shift_coe_norm ha]
  exact sub_le_sub_left (mul_le_of_le_one_right (shift_range ha).1 hz) _

/-- All the finite poles of the B factor lie outside the closed unit disk. -/
theorem B_den {a : ℝ} (ha : 1 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (shift a : ℂ)*z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr (shift_range ha).2) (B_den_bound ha hz))

theorem single_size {a : ℝ} (ha : 1 ≤ a) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖F a z‖ ≤ a + 1 ∧ ‖B a z‖ ≤ a + 1 := by
  have ht := (shift_range ha).2
  constructor
  · rw [F, norm_div, shift_gap_norm ha, div_le_iff₀ (sub_pos.mpr ht), shift_gap_mul ha]
    refine le_trans (norm_sub_le _ _) ?_
    rw [hz, shift_coe_norm ha]
    linarith
  · apply le_trans _ (show (1 : ℝ) ≤ a + 1 by linarith)
    rw [B, norm_div, norm_mul, hz, one_mul, shift_gap_norm ha,
        div_le_iff₀ (norm_pos_iff.mpr (B_den ha hz.le)), one_mul]
    exact B_den_bound ha hz.le

/-- Direct difference quotients bound both factors, without a derivative argument. -/
theorem single_variation {a : ℝ} (ha : 1 ≤ a) {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) :
    ‖F a p - F a z‖ ≤ (a+1) * ‖p-z‖ ∧ ‖B a p - B a z‖ ≤ (a+1) * ‖p-z‖ := by
  have hgap : 0 < 1 - shift a := sub_pos.mpr (shift_range ha).2
  have hbasic : ‖p-z‖ / (1 - shift a) ≤ (a+1) * ‖p-z‖ := by
    rw [div_le_iff₀ hgap, mul_right_comm, shift_gap_mul ha]
    linarith [norm_nonneg (p-z)]
  constructor
  · rw [F, F, div_sub_div_same, sub_sub_sub_cancel_right, norm_div, shift_gap_norm ha]
    exact hbasic
  · have he : B a p - B a z =
        ((p-z) * (1 - (shift a : ℂ))) / ((1 - shift a * p) * (1 - shift a * z)) := by
      rw [B, B, div_sub_div _ _ (B_den ha hp.le) (B_den ha hz.le)]
      congr 1
      ring
    rw [he, norm_div, norm_mul, norm_mul, shift_gap_norm ha]
    calc
      _ ≤ (‖p-z‖ * (1 - shift a)) / ((1-shift a)*(1-shift a)) :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hgap.le) (mul_pos hgap hgap)
          (mul_le_mul (B_den_bound ha hp.le) (B_den_bound ha hz.le) hgap.le (norm_nonneg _))
      _ = ‖p-z‖ / (1-shift a) := mul_div_mul_right _ _ hgap.ne'
      _ ≤ _ := hbasic

end Hinf
end

/-! ## The rational peak kernel -/

section
/-! The rational peak used to encode a half-plane on the unit circle. -/

open scoped ComplexConjugate
noncomputable section
namespace Hinf

/-- A peak of width ρ centered at w. -/
def kernel (ρ : ℝ) (w z : ℂ) : ℂ :=
  (ρ : ℂ) / (1 - (1 - (ρ : ℂ)) * (conj w * z))

private theorem unit_conj_self {w : ℂ} (hw : ‖w‖ = 1) : conj w * w = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw, one_pow,
    Complex.ofReal_one]

theorem kernel_center {ρ : ℝ} {w : ℂ} (hρ : 0 < ρ) (hw : ‖w‖ = 1) :
    kernel ρ w w = 1 := by
  rw [kernel, unit_conj_self hw, mul_one, sub_sub_cancel]
  exact div_self (Complex.ofReal_ne_zero.mpr hρ.ne')

theorem kernel_den_re {ρ : ℝ} {w z : ℂ} (hρ1 : ρ ≤ 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) :
    ρ ≤ (1 - (1 - (ρ : ℂ)) * (conj w * z)).re := by
  have ht : (conj w * z).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rwa [norm_mul, Complex.norm_conj, hw, one_mul]
  rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.re_ofReal_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ1) (sub_nonneg.mpr ht)]

/-- Stability of the displayed fraction on the closed unit disk. -/
theorem kernel_den_ne_zero {ρ : ℝ} {w z : ℂ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) :
    1 - (1 - (ρ : ℂ)) * (conj w * z) ≠ 0 := by
  have h := kernel_den_re hρ1 hw hz
  intro he
  rw [he, Complex.zero_re] at h
  exact (not_le.mpr hρ) h

/-- The disk bound and the spatial decay needed in the uniform estimate. -/
theorem kernel_bounds {ρ : ℝ} {w z : ℂ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    ‖kernel ρ w z‖ ^ 2 + ‖1 - kernel ρ w z‖ ^ 2 ≤ 1 ∧
    ‖z - w‖ * ‖kernel ρ w z‖ ≤ 2 * ρ := by
  let t := conj w * z
  let d := 1 - (1 - (ρ : ℂ)) * t
  let k := kernel ρ w z
  have ht : ‖t‖ = 1 := by rw [show t = conj w * z from rfl, norm_mul, Complex.norm_conj, hw, hz, one_mul]
  have hd : ρ ≤ d.re := kernel_den_re hρ1 hw hz.le
  have hne : d ≠ 0 := kernel_den_ne_zero hρ hρ1 hw hz.le
  have heq : k * d = (ρ : ℂ) := div_mul_cancel₀ _ hne
  have hreal : Complex.normSq k ≤ k.re := by
    have h : (Complex.normSq k : ℂ) * d = (ρ : ℂ) * conj k := by
      rw [← Complex.mul_conj, mul_right_comm k (conj k) d, heq]
    have hr := congrArg Complex.re h
    simp only [Complex.re_ofReal_mul, Complex.conj_re] at hr
    apply le_of_mul_le_mul_right _ hρ
    calc
      Complex.normSq k * ρ ≤ Complex.normSq k * d.re :=
        mul_le_mul_of_nonneg_left hd (Complex.normSq_nonneg k)
      _ = k.re * ρ := hr.trans (mul_comm _ _)
  have hdisk : ‖k‖ ^ 2 + ‖1 - k‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, map_one, one_mul, Complex.conj_re]
    linarith
  refine ⟨hdisk, ?_⟩
  have hk : ‖k‖ ≤ 1 := by nlinarith [sq_nonneg ‖1 - k‖]
  have haway : (1 - t) * k = (ρ : ℂ) * (1 - t * k) := by
    calc
      _ = k * d - (ρ : ℂ) * t * k := by dsimp [d]; ring
      _ = _ := by rw [heq]; ring
  have hdist : ‖z - w‖ = ‖1 - t‖ := by
    calc
      _ = ‖conj w * (z - w)‖ := by rw [norm_mul, Complex.norm_conj, hw, one_mul]
      _ = ‖t - 1‖ := by rw [mul_sub, unit_conj_self hw]
      _ = ‖1 - t‖ := norm_sub_rev _ _
  change ‖z - w‖ * ‖k‖ ≤ 2 * ρ
  rw [hdist, ← norm_mul, haway, norm_mul, Complex.norm_of_nonneg hρ.le, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hρ.le
  calc
    ‖1 - t * k‖ ≤ ‖(1 : ℂ)‖ + ‖t * k‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one, norm_mul, ht, one_mul]; linarith

/-- If w is nearest to z, then a distinct center v has a small contribution. -/
theorem other_kernel {w v z : ℂ} {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hsep : ε ^ 5 ≤ ‖w - v‖)
    (hnear : ‖z - w‖ ≤ ‖z - v‖) : ‖kernel (ε ^ 12) v z‖ ≤ 4 * ε ^ 7 := by
  have htri : ε ^ 5 ≤ 2 * ‖z - v‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub w z v
    rw [norm_sub_rev w z] at h
    linarith
  have htail := (kernel_bounds (pow_pos he 12) (pow_le_one₀ he.le he1) hv hz).2
  apply le_of_mul_le_mul_left _ (pow_pos he 5)
  calc
    ε ^ 5 * ‖kernel (ε ^ 12) v z‖ ≤ 2 * ‖z - v‖ * ‖kernel (ε ^ 12) v z‖ :=
      mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    _ = 2 * (‖z - v‖ * ‖kernel (ε ^ 12) v z‖) := mul_assoc _ _ _
    _ ≤ 2 * (2 * ε ^ 12) := mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = ε ^ 5 * (4 * ε ^ 7) := by ring

end Hinf
end
end

/-! ## Extending estimates from one site to nearby frequencies -/

section
namespace Hinf

/-- The two-coordinate Cauchy–Schwarz bound for a contractive pair of weights. -/
private lemma weighted_sq {a b : ℝ} (c e : ℝ) (hw : a ^ 2 + b ^ 2 ≤ 1) :
    (a * c + b * e) ^ 2 ≤ c ^ 2 + e ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hw (add_nonneg (sq_nonneg c) (sq_nonneg e))
  nlinarith only [h, sq_nonneg (a * e - b * c)]

/-- A squared bound with margin at least one half can be linearized. -/
private lemma from_square {t q r : ℝ} (hq : 1 / 2 ≤ q) (hr : 0 ≤ r)
    (h : t ^ 2 ≤ q ^ 2 + r) : t ≤ q + r := by
  have hsq : t ^ 2 ≤ (q + r) ^ 2 := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hq hr, sq_nonneg r]
  exact le_of_sq_le_sq hsq (by linarith only [hq, hr])

/-- Pointwise transition from a site bound to an error bound at any frequency.
Here x is the value at the test site, y is the value at the chosen frequency,
d is the ideal peak coefficient, k is the kernel weight, and G is the target. -/
theorem uniform_step {k x y d G : ℂ} {M s δ : ℝ}
    (hs : 0 ≤ s) (hM : 0 ≤ M) (hδ : δ ≤ 1/2)
    (hk : ‖k‖ ^ 2 + ‖1 - k‖ ^ 2 ≤ 1)
    (hx : ‖d - (s : ℂ) * x‖ ^ 2 ≤ (1 - δ) ^ 2 + s ^ 2 * M ^ 2)
    (hy : ‖y‖ ≤ M) (hxy : ‖k‖ * ‖x - y‖ ≤ M * s ^ 2)
    (hG : ‖G - d * k‖ ≤ 2 * s ^ 2) :
    ‖G - (s : ℂ) * y‖ ≤ 1 - δ + 2 * s ^ 2 * M ^ 2 + M * s ^ 3 + 2 * s ^ 2 := by
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  have hsy : ‖(s : ℂ) * y‖ ^ 2 ≤ s ^ 2 * M ^ 2 := by
    rw [norm_mul, hsn, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg y), abs_of_nonneg hM]
    exact hy
  have hmain :
      ‖k * (d - (s : ℂ) * x) - (1 - k) * ((s : ℂ) * y)‖ ≤
        1 - δ + 2 * s ^ 2 * M ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul (1 - k)]
    apply from_square (by linarith only [hδ]) (by positivity)
    exact (weighted_sq _ _ hk).trans (by linarith only [hx, hsy])
  have hvar : ‖(s : ℂ) * (k * (x - y))‖ ≤ M * s ^ 3 := by
    rw [norm_mul, norm_mul, hsn]
    exact (mul_le_mul_of_nonneg_left hxy hs).trans (by ring_nf; exact le_rfl)
  have hsplit : G - (s : ℂ) * y =
      (k * (d - (s : ℂ) * x) - (1 - k) * ((s : ℂ) * y)) +
      (s : ℂ) * (k * (x - y)) + (G - d * k) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hmain hvar)) hG)

open scoped ComplexConjugate

/-- The half-plane condition at a test site controls the squared error at peak height. -/
theorem site_bound {u x : ℂ} {M b L s δ : ℝ}
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hLdef : L = 1 + s*b - δ) (hu : ‖u‖ = 1)
    (hx : ‖x‖ ≤ M) (hproj : b ≤ (conj u * x).re) :
    ‖(L : ℂ) * u - (s : ℂ) * x‖ ^ 2 ≤ (1 - δ) ^ 2 + s ^ 2 * M ^ 2 := by
  have expand : ‖(L : ℂ) * u - (s : ℂ) * x‖ ^ 2 =
      L ^ 2 * ‖u‖ ^ 2 + s ^ 2 * ‖x‖ ^ 2 - 2 * L * s * (conj u * x).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have height : L ^ 2 - 2 * L * s * b = (1 - δ) ^ 2 - (s * b) ^ 2 := by
    rw [hLdef]
    ring
  have hsize := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) (sq_nonneg s)
  have hcross := mul_le_mul_of_nonneg_left hproj (show 0 ≤ 2 * L * s by positivity)
  rw [expand, hu]
  linarith only [height, hsize, hcross, sq_nonneg (s * b)]

end Hinf
end

/-! ## Tails of the other peaks -/

section
namespace Hinf

/-- The rounding error at a chosen peak and the tails of all other peaks
together have norm at most twice the common error budget. -/
theorem sum_tail {ι : Type} [Fintype ι] (i : ι) (d k : ι → ℂ) (D : ℂ)
    {s r : ℝ} (hr : 0 ≤ r) (hd : ∀ j, ‖d j‖ ≤ 2) (hk : ‖k i‖ ≤ 1)
    (hother : ∀ j, j ≠ i → ‖k j‖ ≤ r) (hround : ‖d i - D‖ ≤ s^2)
    (hcount : (Fintype.card ι : ℝ) * (2*r) ≤ s^2) :
    ‖(∑ j, d j * k j) - D * k i‖ ≤ 2*s^2 := by
  classical
  let rest := Finset.univ.erase i
  have hmain : ‖(d i - D) * k i‖ ≤ s^2 := by
    rw [norm_mul]
    exact (mul_le_mul hround hk (norm_nonneg _) (sq_nonneg s)).trans_eq (mul_one _)
  have htail : ‖∑ j ∈ rest, d j * k j‖ ≤ s^2 := by
    calc
      _ ≤ ∑ j ∈ rest, ‖d j * k j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ rest, 2*r := by
        apply Finset.sum_le_sum
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [norm_mul]
        exact mul_le_mul (hd j) (hother j hji) (norm_nonneg _) (by positivity)
      _ = (rest.card : ℝ) * (2*r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * (2*r) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ rest)) (by positivity)
      _ ≤ s^2 := hcount
  have hsplit : (∑ j, d j * k j) - D * k i =
      (d i - D) * k i + ∑ j ∈ rest, d j * k j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => d j * k j) (Finset.mem_univ i)]
    unfold rest
    ring
  rw [hsplit, two_mul]
  exact (norm_add_le _ _).trans (add_le_add hmain htail)

end Hinf
end

/-! ## Uniform bounds on the unit circle -/

section
/-!
A sufficient condition for uniform approximation by the scaled function ε² h.
This result concerns the error bound for a family of peaks, with explicit hypotheses.
It does not assert that the reduction produces those data in polynomial time.
-/
open scoped ComplexConjugate
namespace Hinf
noncomputable section

private theorem small_powers {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε)
    (hsmall : ε * M^3 ≤ 1) :
    10 * ε ≤ 1 ∧ 8 * M * ε ≤ 1 ∧ (2*M^2 + M + 2)*ε ≤ 1/2 := by
  have hM0 : 0 ≤ M := by linarith
  have sq : 100*M ≤ M^2 := by nlinarith
  have cub : 100*M^2 ≤ M^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg M)]
  have ht : (4*M^2 + 2*M + 4)*ε ≤ 1 := by
    calc
      _ ≤ M^3*ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ ≤ 1 := by rwa [mul_comm]
  have h8 : 8*M*ε ≤ 1 := by
    apply le_trans _ ht
    exact mul_le_mul_of_nonneg_right (by linarith) he.le
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : (10:ℝ) ≤ 8*M) he.le).trans h8,
    h8, by linarith only [ht]⟩

/-- Ideal peak height in normal direction u for a threshold b. -/
def height (ε b : ℝ) : ℝ := 1 + ε^2*b - ε^3

/-- Rational target evaluated at z, with centers w and coefficients d. -/
def peakSum {ι : Type} [Fintype ι] (ε : ℝ) (d w : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ j, d j * kernel (ε^12) (w j) z

private theorem height_bounds {ε M b : ℝ} {u d : ℂ}
    (he : 0 < ε) (he1 : 10*ε ≤ 1) (hM : 0 ≤ M) (hmul : 8*M*ε ≤ 1)
    (hb : |b| ≤ M) (hu : ‖u‖ = 1)
    (hd : ‖d - (height ε b : ℂ) * u‖ ≤ (ε^2)^2) :
    0 ≤ height ε b ∧ ‖d‖ ≤ 2 := by
  have he' : ε ≤ 1 := by linarith
  have low := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sq_nonneg ε)
  have high := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (sq_nonneg ε)
  have sm : ε^2*M ≤ ε*M :=
    mul_le_mul_of_nonneg_right (by nlinarith : ε^2 ≤ ε) hM
  have h3 : ε^3 ≤ ε := by
    simpa using (pow_le_pow_of_le_one he.le he' (show 1 ≤ (3 : ℕ) by decide))
  have h4 : (ε^2)^2 ≤ ε := by
    rw [← pow_mul]
    simpa using (pow_le_pow_of_le_one he.le he' (show 1 ≤ (2*2 : ℕ) by decide))
  have hL : 0 ≤ height ε b := by
    unfold height
    linarith only [low, sm, hmul, he1, h3]
  refine ⟨hL, ?_⟩
  have ht := norm_sub_le_norm_sub_add_norm_sub d ((height ε b : ℂ) * u) 0
  rw [sub_zero, sub_zero, norm_mul, Complex.norm_of_nonneg hL, hu, mul_one] at ht
  refine ht.trans ?_
  refine (add_le_add_right hd _).trans ?_
  unfold height
  linarith only [sm, high, hmul, h4, he1, pow_pos he 3]

/-- The test-site error estimate holds at every frequency on the unit circle.
Here p indexes test sites, w indexes the corresponding peak centers, and u and b
encode the half-planes. The amplitude and variation estimates on h are hypotheses. -/
theorem uniform_error {ι : Type} [Fintype ι] [Nonempty ι]
    (h : ℂ → ℂ) (p w d u : ι → ℂ) (b : ι → ℝ)
    {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε) (hsmall : ε * M^3 ≤ 1)
    (hn : (Fintype.card ι : ℝ) ≤ M)
    (hp : ∀ i, ‖p i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ε^5 ≤ ‖w i - w j‖)
    (hoff : ∀ i, ‖w i - p i‖ ≤ 8*ε^5)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, |b i| ≤ M)
    (hround : ∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ (ε^2)^2)
    (htest : ∀ i, b i ≤ (conj (u i) * h (p i)).re)
    (hsize : ∀ z : ℂ, ‖z‖ = 1 → ‖h z‖ ≤ M)
    (hlip : ∀ (i : ι) (z : ℂ), ‖z‖ = 1 → ‖h (p i) - h z‖ ≤ M*‖z - p i‖) :
    ∀ z : ℂ, ‖z‖ = 1 → ‖peakSum ε d w z - (↑(ε^2) : ℂ) * h z‖ ≤ 1 - ε^3/2 := by
  intro z hz
  obtain ⟨he10, he8, hbudget⟩ := small_powers hM he hsmall
  have hM0 : 0 ≤ M := by linarith
  have he1 : ε ≤ 1 := by linarith
  have he3 : ε^3 ≤ ε := by
    simpa using (pow_le_pow_of_le_one he.le he1 (show 1 ≤ (3 : ℕ) by decide))
  have hδ : ε^3 ≤ 1/2 := by linarith only [he3, he10]
  have hheight := fun j => height_bounds he he10 hM0 he8 (hb j) (hu j) (hround j)
  -- Pick the nearest center. Separate its contribution from those of the other peaks.
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => ‖z - w j‖) Finset.univ_nonempty
  let k := fun j => kernel (ε^12) (w j) z
  obtain ⟨hdisc, hdecay⟩ := kernel_bounds (pow_pos he 12) (pow_le_one₀ he.le he1) (hw i) hz
  change ‖k i‖^2 + ‖1 - k i‖^2 ≤ 1 at hdisc
  change ‖z - w i‖ * ‖k i‖ ≤ 2 * ε^12 at hdecay
  have hki : ‖k i‖ ≤ 1 := by nlinarith only [hdisc, sq_nonneg ‖1 - k i‖]
  have hrest (j : ι) (hne : j ≠ i) : ‖k j‖ ≤ 4 * ε^7 :=
    other_kernel he he1 (hw j) hz (hsep i j (Ne.symm hne)) (hi j (Finset.mem_univ j))
  have hcount : (Fintype.card ι : ℝ) * (2*(4*ε^7)) ≤ (ε^2)^2 := by
    calc
      _ ≤ M * (2*(4*ε^7)) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (8*M*ε^3) * (ε^2)^2 := by ring
      _ ≤ 1 * (ε^2)^2 := by
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ 8*M)).trans he8) (by positivity)
      _ = _ := one_mul _
  have hleak := sum_tail i d k _ (by positivity : 0 ≤ 4*ε^7)
    (fun j => (hheight j).2) hki hrest (hround i) hcount
  -- The kernel damps variation even far away from the nominal site.
  have hloc : ‖k i‖ * ‖z - p i‖ ≤ (ε^2)^2 := by
    have h12 : ε^12 ≤ ε^5 := pow_le_pow_of_le_one he.le he1 (by decide)
    calc
      _ ≤ ‖k i‖ * (‖z - w i‖ + ‖w i - p i‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub ..) (norm_nonneg _)
      _ = ‖z - w i‖ * ‖k i‖ + ‖w i - p i‖ * ‖k i‖ := by ring
      _ ≤ 2 * ε^12 + 8 * ε^5 * 1 :=
        add_le_add hdecay (mul_le_mul (hoff i) hki (norm_nonneg _) (by positivity))
      _ ≤ 10 * ε * ε^4 := by linarith only [h12]
      _ ≤ 1 * ε^4 := mul_le_mul_of_nonneg_right he10 (by positivity)
      _ = _ := by ring
  have hvariation : ‖k i‖ * ‖h (p i) - h z‖ ≤ M*(ε^2)^2 := by
    calc
      _ ≤ ‖k i‖ * (M * ‖z - p i‖) :=
        mul_le_mul_of_nonneg_left (hlip i z hz) (norm_nonneg _)
      _ = M * (‖k i‖ * ‖z - p i‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hloc hM0
  have hsite := site_bound (s := ε^2) (δ := ε^3) (sq_nonneg ε) (hheight i).1
    rfl (hu i) (hsize _ (hp i)) (htest i)
  have hfinish := uniform_step (sq_nonneg ε) hM0 hδ hdisc hsite
    (hsize z hz) hvariation hleak
  refine hfinish.trans ?_
  have h6 : ε^6 ≤ ε^4 := pow_le_pow_of_le_one he.le he1 (by decide)
  linarith only [mul_le_mul_of_nonneg_right hbudget (pow_nonneg he.le 3),
    mul_le_mul_of_nonneg_left h6 hM0]

end
end Hinf
end

/-! ## The forward error bound -/

section
open scoped ComplexConjugate
namespace Hinf
noncomputable section

/-- The function assembled from a split meets every exact segment or endpoint test. -/
theorem split_in_site {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (I : Finset (Fin m)) (hsplit : (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i)
    (p : ℂ) (hp : ‖p‖ = 1) : siteSet a p (splitModel a I p) := by
  unfold siteSet
  split
  · rename_i hend
    rcases hend with rfl | rfl
    · rw [one_pow]; exact (model_endpoints ha I).1
    · exact (endpoint_iff_split ha I).mpr hsplit
  · rw [split_prod]
    apply aggregate ha
    intro i
    apply single_segment (ha i) hp
    unfold chosen
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- An algebraic difference bound on pairs of circle points, without differentiation. -/
theorem model_variation {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (I : Finset (Fin m)) {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) :
    ‖splitModel a I p‖ ≤ weight a ∧
      ‖splitModel a I p - splitModel a I z‖ ≤ (m : ℝ) * weight a * ‖p - z‖ := by
  have hsize (x : ℂ) (hx : ‖x‖ = 1) (i : Fin m) : ‖chosen a I x i‖ ≤ a i + 1 := by
    unfold chosen
    split
    · exact (single_size (ha i) hx).1
    · exact (single_size (ha i) hx).2
  have hv (i : Fin m) :
      ‖chosen a I p i - chosen a I z i‖ ≤ (a i + 1) * ‖p - z‖ := by
    by_cases hi : i ∈ I
    · simpa only [chosen, if_pos hi] using (single_variation (ha i) hp hz).1
    · simpa only [chosen, if_neg hi] using (single_variation (ha i) hp hz).2
  rw [split_prod, split_prod]
  simpa only [weight, Finset.card_univ, Fintype.card_fin] using
    prod_bounds Finset.univ (chosen a I p) (chosen a I z) (fun i => a i + 1)
      ‖p-z‖ (norm_nonneg _) (hsize p hp) (hsize z hz) hv

/-- Forward error estimate. A split produces the displayed approximant for any
finite family of peaks meeting these geometric and rounding hypotheses.
The half-planes must contain the whole allowed set, independently of the split. -/
theorem forward_error {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 1 ≤ a i)
    (I : Finset (Fin m)) (hsplit : (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (p w d u : ι → ℂ) (b : ι → ℝ)
    {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε) (hsmall : ε * M^3 ≤ 1)
    (hA : weight a ≤ M) (hmA : (m : ℝ) * weight a ≤ M)
    (hn : (Fintype.card ι : ℝ) ≤ M)
    (hp : ∀ i, ‖p i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ε^5 ≤ ‖w i - w j‖)
    (hoff : ∀ i, ‖w i - p i‖ ≤ 8*ε^5)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, |b i| ≤ M)
    (hround : ∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ (ε^2)^2)
    (hplanes : ∀ i v, siteSet a (p i) v → b i ≤ (conj (u i) * v).re) :
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖peakSum ε d w z - (↑(ε^2) : ℂ) * splitModel a I z‖ ≤ 1 - ε^3/2 := by
  refine uniform_error (splitModel a I) p w d u b hM he hsmall hn hp hw hsep hoff hu hb
    hround ?_ ?_ ?_
  · intro i
    exact hplanes i _ (split_in_site ha I hsplit _ (hp i))
  · intro z hz
    exact (model_variation ha I hz hz).1.trans hA
  · intro i z hz
    rw [norm_sub_rev z (p i)]
    exact (model_variation ha I (hp i) hz).2.trans
      (mul_le_mul_of_nonneg_right hmA (norm_nonneg _))
end
end Hinf
end

/-! ## The family of half-plane tests -/

section
open scoped ComplexConjugate
namespace Hinf

def ContainsTest {ι : Type} (p u : ι → ℂ) (b : ι → ℝ) (q v : ℂ) (l : ℝ) : Prop :=
  ∃ i, p i = q ∧ u i = v ∧ b i = l

def Covers {ι : Type} (p u : ι → ℂ) (b : ι → ℝ) (q v : ℂ) (lo hi : ℝ) : Prop :=
  ContainsTest p u b q v lo ∧ ContainsTest p u b q (-v) (-hi) ∧
  ContainsTest p u b q (Complex.I*v) 0 ∧ ContainsTest p u b q (-(Complex.I*v)) 0

/-- A finite family of half-plane tests. Four tests at a point specify a segment. -/
structure Frame {m : ℕ} {ι : Type} (a : Fin m → ℝ) (p u : ι → ℂ) (b : ι → ℝ) : Prop where
  site : ∀ i, ‖p i‖ = 1
  unit : ∀ i, ‖u i‖ = 1
  valid : ∀ i v, siteSet a (p i) v → b i ≤ (conj (u i)*v).re
  one : Covers p u b 1 1 1 1
  neg : Covers p u b (-1) ((-1 : ℂ)^m) 1 1
  phases : ∃ Z : Finset ℂ, (∀ q ∈ Z, ‖q‖ = 1) ∧ 4*m < Z.card ∧
    ∀ q ∈ Z, ∃ (v : ℂ) (lo hi t : ℝ), ‖v‖ = 1 ∧ 0 < lo ∧
      (∏ i, (q - (shift (a i) : ℂ))) = (t : ℂ)*v ∧ Covers p u b q v lo hi
end Hinf
end

/-! ## Normalized polynomial pairs -/

section
open Polynomial
namespace Hinf
noncomputable section

variable {m : ℕ}

/-- Evaluation-friendly coordinates on polynomials of degree at most m. -/
def polyOf {m : ℕ} (f : Fin (m+1) → ℂ) : ℂ[X] :=
  ∑ i, C (f i) * X^(i.val)

theorem polyOf_degree (f : Fin (m+1) → ℂ) : (polyOf f).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (Nat.le_of_lt_succ i.isLt))

theorem polyOf_coeff (f : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    (polyOf f).coeff i.val = f i := by
  simp [polyOf, finset_sum_coeff, Fin.val_inj]

theorem polyOf_zero {f : Fin (m+1) → ℂ} (h : polyOf f = 0) : f = 0 := by
  funext i
  rw [← polyOf_coeff f i, h, coeff_zero, Pi.zero_apply]

theorem polyOf_eval (f : Fin (m+1) → ℂ) (p : ℂ) :
    (polyOf f).eval p = ∑ i, f i * p ^ i.val := by
  simp only [polyOf, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]

theorem polyOf_cont {m : ℕ} (p : ℂ) :
    Continuous (fun f : Fin (m+1) → ℂ => (polyOf f).eval p) := by
  simp only [polyOf_eval]
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).mul continuous_const

theorem polyOf_norm {f : Fin (m+1) → ℂ} {p : ℂ}
    (hf : ‖f‖ ≤ 1) (hp : ‖p‖ = 1) :
    ‖(polyOf f).eval p‖ ≤ (m+1:ℝ)^2 := by
  rw [polyOf_eval]
  calc
    _ ≤ ∑ i, ‖f i * p ^ i.val‖ := norm_sum_le ..
    _ ≤ ∑ _i : Fin (m+1), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, hp, one_pow, mul_one]
      exact (norm_le_pi_norm f i).trans hf
    _ = (m:ℝ)+1 := by simp
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) m]

private theorem coeff_pow_lip {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖p^n - z^n‖ ≤ n * ‖p-z‖ := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [show p^(n+1)-z^(n+1)=(p^n-z^n)*p+z^n*(p-z) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, hp, hz, one_pow, mul_one, one_mul, Nat.cast_succ, add_mul,
      one_mul]
    exact add_le_add_right h _

theorem polyOf_lip {f : Fin (m+1) → ℂ} {p z : ℂ}
    (hf : ‖f‖ ≤ 1) (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) :
    ‖(polyOf f).eval p - (polyOf f).eval z‖ ≤ (m+1:ℝ)^2 * ‖p-z‖ := by
  rw [polyOf_eval, polyOf_eval, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖f i * p ^ i.val - f i * z ^ i.val‖ := norm_sum_le ..
    _ ≤ ∑ _i : Fin (m+1), ((m:ℝ)+1) * ‖p-z‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm f i).trans hf)).trans ?_
      apply (coeff_pow_lip hp hz i.val).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact_mod_cast i.isLt.le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      ring

theorem polyOf_reconstruct {P : ℂ[X]} (hP : P.natDegree ≤ m) :
    polyOf (fun i : Fin (m+1) => P.coeff i.val) = P := by
  ext n
  by_cases hn : n < m+1
  · exact polyOf_coeff (fun i : Fin (m+1) => P.coeff i.val) ⟨n, hn⟩
  · have hmn : m < n := Nat.lt_of_succ_le (not_lt.mp hn)
    rw [coeff_eq_zero_of_natDegree_lt ((polyOf_degree _).trans_lt hmn),
        coeff_eq_zero_of_natDegree_lt (hP.trans_lt hmn)]

theorem polyOf_smul (f : Fin (m+1) → ℂ) (c : ℂ) :
    polyOf (c • f) = C c * polyOf f := by
  simp only [polyOf, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- Rescaling both polynomials by the same nonzero complex scalar preserves their quotient. -/
theorem polyOf_normalize {m : ℕ} {P Q : ℂ[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ m) (hne : Q ≠ 0) :
    ∃ f g : Fin (m+1) → ℂ, ‖(f,g)‖ = 1 ∧
      ∃ c : ℂ, c ≠ 0 ∧ polyOf f = C c * P ∧ polyOf g = C c * Q := by
  let f : Fin (m+1) → ℂ := fun i => P.coeff i.val
  let g : Fin (m+1) → ℂ := fun i => Q.coeff i.val
  have hf : polyOf f = P := polyOf_reconstruct hP
  have hg : polyOf g = Q := polyOf_reconstruct hQ
  have hfg : 0 < ‖(f,g)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hgz : g = 0 := congrArg Prod.snd hz
    apply hne
    rw [← hg, hgz]
    simp [polyOf]
  let c : ℂ := ↑(‖(f,g)‖⁻¹)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hfg.ne')
  refine ⟨c • f, c • g, ?_, c, hc, ?_, ?_⟩
  · rw [← Prod.smul_mk, norm_smul, Complex.norm_of_nonneg (inv_pos.mpr hfg).le,
      inv_mul_cancel₀ hfg.ne']
  · rw [polyOf_smul, hf]
  · rw [polyOf_smul, hg]

end
end Hinf
end

/-! ## A non-effective tolerance by compactness -/

section
open Polynomial
open scoped ComplexConjugate
open Set Metric
namespace Hinf
noncomputable section

/-- Approximate feasibility with normalized coefficients and a common phase
at each evaluation point.  The phase remains a free unit even at a zero
of the denominator. -/
def passes {ι : Type} (p u : ι → ℂ) (b : ι → ℝ) (m : ℕ) (t : ℝ) : Prop :=
  ∃ f g : Fin (m+1) → ℂ, ‖(f,g)‖ = 1 ∧ ∃ r : ℂ → ℂ, (∀ z, ‖r z‖ = 1) ∧
    (∀ i, (polyOf g).eval (p i) = (‖(polyOf g).eval (p i)‖ : ℂ) * r (p i)) ∧
    ∀ i, b i * ‖(polyOf g).eval (p i)‖ ≤ (conj (u i * r (p i)) * (polyOf f).eval (p i)).re + t

private abbrev CoeffPhase (m : ℕ) :=
  ((Fin (m+1) → ℂ) × (Fin (m+1) → ℂ)) × (ℂ → ℂ)

private def unitData (m : ℕ) : Set (CoeffPhase m) :=
  {x | ‖x.1‖ = 1 ∧ ∀ z, ‖x.2 z‖ = 1}

private theorem unitData_compact (m : ℕ) : IsCompact (unitData m) := by
  have h := (isCompact_sphere (0 : (Fin (m+1) → ℂ) × (Fin (m+1) → ℂ)) 1).prod
    (isCompact_pi_infinite (fun _ : ℂ => isCompact_sphere (0 : ℂ) 1))
  convert h using 1
  ext x
  simp only [unitData, mem_prod, mem_setOf_eq, mem_sphere, dist_zero_right]

variable {ι : Type} (p u : ι → ℂ) (b : ι → ℝ) (m : ℕ)

private def constraints (t : ℝ) : Set (CoeffPhase m) :=
  {x | ∀ i, (polyOf x.1.2).eval (p i) =
      (‖(polyOf x.1.2).eval (p i)‖ : ℂ) * x.2 (p i) ∧
    b i * ‖(polyOf x.1.2).eval (p i)‖ ≤
      (conj (u i * x.2 (p i)) * (polyOf x.1.1).eval (p i)).re + t}

private theorem constraints_closed (t : ℝ) : IsClosed (constraints p u b m t) := by
  unfold constraints
  rw [setOf_forall]
  apply isClosed_iInter
  intro i
  have hf : Continuous (fun x : CoeffPhase m => (polyOf x.1.1).eval (p i)) :=
    (polyOf_cont (p i)).comp continuous_fst.fst
  have hg : Continuous (fun x : CoeffPhase m => (polyOf x.1.2).eval (p i)) :=
    (polyOf_cont (p i)).comp continuous_fst.snd
  have hr : Continuous (fun x : CoeffPhase m => x.2 (p i)) :=
    (continuous_apply (p i)).comp continuous_snd
  exact (isClosed_eq hg ((Complex.continuous_ofReal.comp hg.norm).mul hr)).inter
    (isClosed_le (continuous_const.mul hg.norm)
      ((Complex.continuous_re.comp ((continuous_const.mul hr).star.mul hf)).add continuous_const))

/-- For fixed data, feasibility at every positive tolerance implies exact
feasibility. The proof gives no numerical lower bound on the gap. -/
theorem compact_gap : ∃ t : ℝ, 0 < t ∧ (passes p u b m t → passes p u b m 0) := by
  by_cases h : ∀ t : ℝ, 0 < t → passes p u b m t
  · let T := {t : ℝ // 0 < t}
    let one : T := ⟨1, one_pos⟩
    letI : Nonempty T := ⟨one⟩
    let S := fun t : T => unitData m ∩ constraints p u b m t.val
    have hmono (s t : T) (hle : s.val ≤ t.val) : S s ⊆ S t := by
      rintro x ⟨hx, hi⟩
      exact ⟨hx, fun i => ⟨(hi i).1, (hi i).2.trans (add_le_add_left hle _)⟩⟩
    have hd : Directed (· ⊇ ·) S := by
      intro s t
      let v : T := ⟨min s.val t.val, lt_min s.property t.property⟩
      exact ⟨v, hmono v s (min_le_left _ _), hmono v t (min_le_right _ _)⟩
    have hn (t : T) : (S t).Nonempty := by
      obtain ⟨f, g, hfg, r, hr, phase, bounds⟩ := h t.val t.property
      exact ⟨((f,g),r), ⟨hfg,hr⟩, fun i => ⟨phase i, bounds i⟩⟩
    have hc (t : T) : IsCompact (S t) :=
      (unitData_compact m).inter_right (constraints_closed p u b m t.val)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      S hd hn hc (fun t => (hc t).isClosed)
    have hall := mem_iInter.mp hx
    refine ⟨1, one_pos, fun _ => ⟨x.1.1, x.1.2, (hall one).1.1, x.2, (hall one).1.2,
      fun i => ((hall one).2 i).1, fun i => ?_⟩⟩
    rw [add_zero]
    exact le_of_forall_pos_le_add fun t ht => ((hall ⟨t, ht⟩).2 i).2
  · push_neg at h
    obtain ⟨t, ht, fail⟩ := h
    exact ⟨t, ht, fun ok => (fail ok).elim⟩

end
end Hinf
end

/-! ## Recovering a line segment from four inequalities -/

section
open scoped ComplexConjugate
namespace Hinf

/-- Choosing an arbitrary phase for zero keeps the formula valid even there. -/
theorem phase_exists (Q : ℂ) : ∃ r : ℂ, ‖r‖ = 1 ∧ Q = (‖Q‖ : ℂ) * r := by
  by_cases h : Q = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  have hne : ‖Q‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨Q / (‖Q‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg Q), div_self hne]
  · rw [mul_div_cancel₀ Q (Complex.ofReal_ne_zero.mpr hne)]

/-- The four projected bounds enforce a single real segment in the frame u*r.
No lower bound on the denominator is required. -/
theorem compass {P Q r u : ℂ} {lo hi : ℝ}
    (hu : ‖u‖ = 1) (hr : ‖r‖ = 1) (hQ : Q = (‖Q‖ : ℂ) * r)
    (hc1 : lo * ‖Q‖ ≤ (conj (u*r) * P).re)
    (hc2 : -hi * ‖Q‖ ≤ (conj ((-u)*r) * P).re)
    (hc3 : 0 ≤ (conj ((Complex.I * u)*r) * P).re)
    (hc4 : 0 ≤ (conj ((-(Complex.I * u))*r) * P).re) :
    (conj u * P * conj Q).im = 0 ∧ (0 < lo → (P = 0 ↔ Q = 0)) ∧
    (lo = 1 → hi = 1 → P = u * Q) := by
  rw [neg_mul, map_neg, neg_mul, Complex.neg_re, neg_nonneg] at hc4
  have him := le_antisymm hc4 hc3
  rw [mul_assoc Complex.I, map_mul, Complex.conj_I, neg_mul, neg_mul,
    Complex.neg_re, mul_assoc Complex.I, Complex.I_mul_re, neg_neg] at him
  rw [neg_mul, neg_mul, map_neg, neg_mul, Complex.neg_re, neg_le_neg_iff] at hc2
  have hunit : (u*r) * conj (u*r) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, hu, hr, one_mul,
      one_pow, Complex.ofReal_one]
  have hreal : ∀ x : ℝ, (conj (u*r) * P).re = x → P = (x : ℂ) * (u*r) := by
    intro x hx
    have hx' : conj (u*r) * P = (x : ℂ) := Complex.ext hx him
    rw [← hx', mul_comm (conj (u*r) * P), ← mul_assoc, hunit, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hprod : conj u * P * conj Q = (‖Q‖ : ℂ) * (conj (u*r) * P) := by
      conv_lhs => rw [hQ]
      rw [map_mul, Complex.conj_ofReal, map_mul]
      ring
    rw [hprod, Complex.im_ofReal_mul, him, mul_zero]
  · intro hlo
    constructor
    · intro hP
      rw [hP, mul_zero, Complex.zero_re] at hc1
      by_contra hne
      exact (not_lt.mpr hc1) (mul_pos hlo (norm_pos_iff.mpr hne))
    · intro hzero
      rw [hzero, norm_zero, mul_zero] at hc1 hc2
      rw [hreal 0 (le_antisymm hc2 hc1), Complex.ofReal_zero, zero_mul]
  · intro hlo hhi
    rw [hlo, one_mul] at hc1
    rw [hhi, one_mul] at hc2
    calc
      P = (‖Q‖ : ℂ) * (u*r) := hreal _ (le_antisymm hc2 hc1)
      _ = u * ((‖Q‖ : ℂ) * r) := mul_left_comm _ _ _
      _ = u * Q := congrArg (u * ·) hQ.symm

end Hinf
end

/-! ## Reversal and the exact phase identity -/

section
/-!
Finite phase rigidity. The polynomial reverse-conjugation is taken at a
prescribed order so the identity also covers polynomials of smaller degree.
-/

open Polynomial
open scoped ComplexConjugate

namespace Hinf

noncomputable def phaseStar (d : ℕ) (U : ℂ[X]) : ℂ[X] :=
  (reflect d U).map (starRingEnd ℂ)

theorem phaseStar_degree {d : ℕ} {U : ℂ[X]} (hU : U.natDegree ≤ d) :
    (phaseStar d U).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [phaseStar, coeff_map, coeff_reflect, revAt_eq_self_of_lt hN,
    coeff_eq_zero_of_natDegree_lt (hU.trans_lt hN), map_zero]

theorem phaseStar_eval {d : ℕ} {U : ℂ[X]} (hU : U.natDegree ≤ d)
    {x : ℂ} (hx : x ≠ 0) :
    (phaseStar d U).eval x = x^d * conj (U.eval (conj x⁻¹)) := by
  letI : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero hx)
  have he := eval₂_reflect_mul_pow (starRingEnd ℂ) x⁻¹ d U hU
  rw [invOf_eq_inv, inv_inv, inv_pow, ← div_eq_mul_inv] at he
  have e : (starRingEnd ℂ) (conj x⁻¹) = x⁻¹ := starRingEnd_self_apply _
  have he' := eval₂_at_apply (p := U) (starRingEnd ℂ) (conj x⁻¹)
  rw [e] at he'
  rw [phaseStar, eval_map, (div_eq_iff (pow_ne_zero d hx)).mp he, he', mul_comm]

theorem phaseStar_circle {d : ℕ} {U : ℂ[X]} (hU : U.natDegree ≤ d)
    {x : ℂ} (hx : ‖x‖ = 1) :
    (phaseStar d U).eval x = x^d * conj (U.eval x) := by
  have hne : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  rw [phaseStar_eval hU hne, Complex.inv_eq_conj hx, starRingEnd_self_apply]

theorem phaseStar_coprime {d : ℕ} {T : ℂ[X]} (hT : T.natDegree = d)
    (hroots : ∀ x : ℂ, T.eval x = 0 → ‖x‖ < 1) :
    IsCoprime T (phaseStar d T) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro x
  change T.eval x ≠ 0 ∨ (phaseStar d T).eval x ≠ 0
  by_cases h : T.eval x = 0
  · right
    by_cases hx : x = 0
    · subst x
      have hne : T ≠ 0 := by
        intro he
        have hm := hroots 1 (by simp [he])
        simp at hm
      rw [← coeff_zero_eq_eval_zero, phaseStar, coeff_map, coeff_reflect, revAt_zero,
        ← hT]
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (leadingCoeff_ne_zero.mpr hne)
    · rw [phaseStar_eval hT.le hx]
      apply mul_ne_zero (pow_ne_zero _ hx)
      intro hc
      have hc' : T.eval (conj x⁻¹) = 0 := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hc
      have hbad := hroots _ hc'
      rw [Complex.norm_conj, norm_inv] at hbad
      have hn := one_lt_inv₀ (norm_pos_iff.mpr hx)
      exact (not_lt_of_ge (hn.mpr (hroots x h)).le) hbad
  · exact Or.inl h

theorem exact_phase {d : ℕ} {T U : ℂ[X]} {Z : Finset ℂ}
    (hT : T.natDegree = d)
    (hroots : ∀ x : ℂ, T.eval x = 0 → ‖x‖ < 1)
    (hU : U.natDegree ≤ d)
    (hZ : ∀ p ∈ Z, ‖p‖ = 1) (hcard : 2*d < Z.card)
    (hphase : ∀ p ∈ Z, (U.eval p * conj (T.eval p)).im = 0) :
    ∃ c : ℂ, U = C c * T := by
  have he : U * phaseStar d T - phaseStar d U * T = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z ?_ ?_
    · intro p hp
      rw [eval_sub, eval_mul, eval_mul, phaseStar_circle hT.le (hZ p hp),
        phaseStar_circle hU (hZ p hp), sub_eq_zero]
      have hv := Complex.conj_eq_iff_im.mpr (hphase p hp)
      rw [map_mul, starRingEnd_self_apply] at hv
      calc
        _ = p ^ d * (U.eval p * conj (T.eval p)) := by ring
        _ = p ^ d * (conj (U.eval p) * T.eval p) := by rw [hv]
        _ = _ := by ring
    · refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans ?_) hcard
      rw [two_mul]
      exact max_le (natDegree_mul_le.trans (Nat.add_le_add hU (phaseStar_degree hT.le)))
        (natDegree_mul_le.trans (Nat.add_le_add (phaseStar_degree hU) hT.le))
  have hdvd : T ∣ U := by
    apply (phaseStar_coprime hT hroots).dvd_of_dvd_mul_right
    rw [sub_eq_zero.mp he]
    exact dvd_mul_left _ _
  rcases hdvd with ⟨q, hq⟩
  by_cases hz : U = 0
  · exact ⟨0, by simp [hz]⟩
  have hne : T * q ≠ 0 := hq ▸ hz
  rw [hq, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hT] at hU
  have hq0 : q.natDegree = 0 := by omega
  exact ⟨q.coeff 0, hq.trans (by rw [← eq_C_of_natDegree_eq_zero hq0, mul_comm])⟩

end Hinf
end

/-! ## Allocating the factors to two polynomials -/

section
/-!
## Recovering a split from an exact factorization

Each occurrence of a root is removed separately. Equal inputs and roots at
zero are permitted. No information about the poles of the original quotient
is required.
-/
open Polynomial
namespace Hinf

/-- Remove one specified linear factor of a product. -/
private lemma take_linear {P J D : ℂ[X]} {t : ℂ}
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

/-- The extra copies of zero leave the endpoint magnitude unchanged. -/
private lemma monomial_endpoints {P J : ℂ[X]} {c : ℂ} (hc : c ≠ 0) (m : ℕ)
    (h : P * J = C c * X^m) :
    ‖P.eval (-1)‖ = ‖P.eval 1‖ ∧ ‖J.eval (-1)‖ = ‖J.eval 1‖ := by
  induction m generalizing P J with
  | zero =>
    rw [pow_zero, mul_one] at h
    have hne : P * J ≠ 0 := by rw [h]; exact C_ne_zero.mpr hc
    obtain ⟨hp, hj⟩ := mul_ne_zero_iff.mp hne
    have hd := natDegree_mul hp hj
    rw [h, natDegree_C] at hd
    obtain ⟨hP, hJ⟩ := Nat.add_eq_zero.mp hd.symm
    rw [eq_C_of_natDegree_eq_zero hP, eq_C_of_natDegree_eq_zero hJ]
    simp
  | succ m ih =>
    have he : P * J = (X - C (0:ℂ)) * (C c * X^m) := by
      rw [h, pow_succ, map_zero, sub_zero]; ring
    rcases take_linear he with ⟨P',hp,he'⟩ | ⟨J',hj,he'⟩
    · obtain ⟨hp',hj⟩ := ih he'
      rw [hp, map_zero, sub_zero]
      simp only [eval_mul, eval_X, norm_mul, norm_neg, norm_one, one_mul, hp', hj, and_self]
    · obtain ⟨hp,hj'⟩ := ih he'
      rw [hj, map_zero, sub_zero]
      simp only [eval_mul, eval_X, norm_mul, norm_neg, norm_one, one_mul, hp, hj', and_self]

/-- A linear factor contributes its weight to the endpoint magnitude ratio. -/
private lemma add_factor {P : ℂ[X]} {a b : ℝ} (ha : 1 ≤ a)
    (hp : ‖P.eval (-1)‖ = b * ‖P.eval 1‖) :
    ‖((X - C (shift a : ℂ)) * P).eval (-1)‖ =
      a * b * ‖((X - C (shift a : ℂ)) * P).eval 1‖ := by
  have ht : 1 + shift a = a * (1 - shift a) := by
    have hn : a + 1 ≠ 0 := by linarith
    unfold shift
    field_simp
    ring
  have htc : (-1 : ℂ) - shift a = -(a : ℂ) * (1 - shift a) := by
    have htc' : 1 + (shift a : ℂ) = (a : ℂ) * (1 - shift a) := by
      exact_mod_cast ht
    rw [neg_mul, ← htc']; ring
  simp only [eval_mul, eval_sub, eval_X, eval_C, htc, norm_mul, norm_neg, hp,
    Complex.norm_of_nonneg (by linarith : 0 ≤ a)]
  ring

/-- Partition the indices of the linear factors according to the polynomial
to which they belong. The same root can occur in both polynomials. -/
private theorem allocate {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {P J : ℂ[X]} {c : ℂ} (hc : c ≠ 0) (S : Finset (Fin m))
    (hfact : P * J = C c * (X^m * ∏ i ∈ S, (X - C (shift (a i) : ℂ)))) :
    ∃ I ⊆ S, ‖P.eval (-1)‖ = (∏ i ∈ I, a i) * ‖P.eval 1‖ ∧
      ‖J.eval (-1)‖ = (∏ i ∈ S \ I, a i) * ‖J.eval 1‖ := by
  induction S using Finset.induction_on generalizing P J with
  | empty =>
    rw [Finset.prod_empty, mul_one] at hfact
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simpa using monomial_endpoints hc m hfact
  | @insert i S hi ih =>
    have h : P * J = (X - C (shift (a i) : ℂ)) *
        (C c * (X^m * ∏ j ∈ S, (X - C (shift (a j) : ℂ)))) := by
      rw [hfact, Finset.prod_insert hi]; ring
    rcases take_linear h with ⟨P',hp,h'⟩ | ⟨J',hj,h'⟩
    · obtain ⟨I, hI, hP', hJ⟩ := ih h'
      have hiI : i ∉ I := fun hei => hi (hI hei)
      have hiS : i ∉ S \ I := fun hei => hi (Finset.mem_sdiff.mp hei).1
      refine ⟨insert i I, Finset.insert_subset_insert _ hI, ?_, ?_⟩
      · rw [hp, Finset.prod_insert hiI]
        exact add_factor (ha i) hP'
      · rw [Finset.insert_sdiff_insert, Finset.sdiff_insert, Finset.erase_eq_of_notMem hiS]
        exact hJ
    · obtain ⟨I, hI, hP, hJ'⟩ := ih h'
      have hiI : i ∉ I := fun hei => hi (hI hei)
      have hiS : i ∉ S \ I := fun hei => hi (Finset.mem_sdiff.mp hei).1
      refine ⟨I, hI.trans (Finset.subset_insert _ _), hP, ?_⟩
      rw [hj, Finset.insert_sdiff_of_notMem _ hiI, Finset.prod_insert hiS]
      exact add_factor (ha i) hJ'

/-- Exact factorization and equality of endpoint magnitudes force an equal-product split. -/
theorem exact_split {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {P J : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hfact : P * J = C c * (X^m * ∏ i, (X - C (shift (a i) : ℂ))))
    (hone : ‖P.eval 1‖ = ‖J.eval 1‖) (hneg : ‖P.eval (-1)‖ = ‖J.eval (-1)‖) :
    ∃ I : Finset (Fin m), (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i := by
  have hne : P.eval 1 * J.eval 1 ≠ 0 := by
    rw [← eval_mul, hfact, eval_mul, eval_C, eval_mul, eval_pow, eval_X,
      one_pow, one_mul, eval_prod]
    apply mul_ne_zero hc
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [eval_sub, eval_X, eval_C, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_ne_zero]
    exact (sub_pos.mpr (shift_range (ha i)).2).ne'
  obtain ⟨I, _, hp, hj⟩ := allocate ha hc Finset.univ hfact
  refine ⟨I, ?_⟩
  rw [Finset.compl_eq_univ_sdiff]
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (mul_ne_zero_iff.mp hne).2)
  rw [← hj, ← hneg, hp, hone]

end Hinf
end

/-! ## The exact factorization forces equal products -/

section
open Polynomial
open scoped ComplexConjugate

namespace Hinf

/-- Reversing Q turns the phase test at each unit sample into a real
cross-product for two polynomials of degree at most twice the prescribed
order. The endpoints then recover the equal-product split. -/
theorem rigid_split {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {P Q : ℂ[X]} (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m) (hn : P ≠ 0 ∨ Q ≠ 0)
    {Z : Finset ℂ} (hZ : ∀ p ∈ Z, ‖p‖ = 1) (hcard : 4*m < Z.card)
    (heq : ∀ p ∈ Z, P.eval p = 0 ↔ Q.eval p = 0)
    (him : ∀ p ∈ Z, (conj (∏ i, (p - (shift (a i) : ℂ))) *
      P.eval p * conj (Q.eval p)).im = 0)
    (he1 : P.eval 1 = Q.eval 1) (he2 : P.eval (-1) = (-1 : ℂ)^m * Q.eval (-1)) :
    ∃ I : Finset (Fin m), (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i := by
  let T : ℂ[X] := X^m * ∏ i, (X - C (shift (a i) : ℂ))
  have hT : T.natDegree = 2*m := by
    have hnz : (∏ i, (X - C (shift (a i) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    rw [show T = _ from rfl, natDegree_mul (pow_ne_zero _ X_ne_zero) hnz,
      natDegree_X_pow, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
    simp [two_mul]
  have hTe (x : ℂ) : T.eval x = x^m * ∏ i, (x - (shift (a i) : ℂ)) := by
    simp only [T, eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_C]
  have hroots (x : ℂ) (hx : T.eval x = 0) : ‖x‖ < 1 := by
    rw [hTe] at hx
    rcases mul_eq_zero.mp hx with h | h
    · have hx0 : x = 0 := by_contra fun hne => pow_ne_zero m hne h
      simp [hx0]
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
      rw [sub_eq_zero.mp hi, Complex.norm_of_nonneg (shift_range (ha i)).1]
      exact (shift_range (ha i)).2
  have hU : (P * phaseStar m Q).natDegree ≤ 2*m := by
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hP (phaseStar_degree hQ))
  have hphase (p : ℂ) (hp : p ∈ Z) :
      ((P * phaseStar m Q).eval p * conj (T.eval p)).im = 0 := by
    have hunit : p^m * conj (p^m) = 1 := by
      rw [Complex.mul_conj', norm_pow, hZ p hp]
      simp
    rw [eval_mul, phaseStar_circle hQ (hZ p hp), hTe, map_mul]
    convert him p hp using 1
    congr 1
    calc
      _ = (p^m * conj (p^m)) * (conj (∏ i, (p - (shift (a i) : ℂ))) *
          P.eval p * conj (Q.eval p)) := by ring
      _ = _ := by rw [hunit, one_mul]
  obtain ⟨c, hfact⟩ := exact_phase hT hroots hU hZ (by omega) hphase
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, zero_mul] at hfact
    have hp (p : ℂ) (hp : p ∈ Z) : P.eval p = 0 := by
      have hzero : (P * phaseStar m Q).eval p = 0 := by rw [hfact, eval_zero]
      rw [eval_mul, phaseStar_circle hQ (hZ p hp)] at hzero
      have hne : p ≠ 0 := norm_ne_zero_iff.mp (by simp [hZ p hp])
      rcases mul_eq_zero.mp hzero with h | h
      · exact h
      · apply (heq p hp).mpr
        exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
          ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m hne))
    rcases hn with h | h
    · exact h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Z hp (by omega))
    · exact h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q Z
        (fun p h => (heq p h).mp (hp p h)) (by omega))
  apply exact_split ha hc hfact
  · rw [phaseStar_circle hQ (norm_one : ‖(1 : ℂ)‖ = 1), he1]
    simp
  · rw [phaseStar_circle hQ (by simp : ‖(-1 : ℂ)‖ = 1), he2, norm_mul, norm_mul,
      Complex.norm_conj]

end Hinf
end

/-! ## From exact tests to Product Partition -/

section
open Polynomial
open scoped ComplexConjugate
namespace Hinf

/-- The product partition question on a list of positive real numbers. -/
def Split {m : ℕ} (a : Fin m → ℝ) : Prop :=
  ∃ I : Finset (Fin m), (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i

/-- The limiting test system forces a partition, even at sample points where
the two limiting polynomials could vanish simultaneously. -/
theorem tests_split {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {ι : Type} {p u : ι → ℂ} {b : ι → ℝ} (frame : Frame a p u b)
    (h : passes p u b m 0) : Split a := by
  obtain ⟨f, g, hnorm, r, hr, hphase, htest⟩ := h
  let P := polyOf f
  let Q := polyOf g
  have hn : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra! hzero
    simp [polyOf_zero (show polyOf f = 0 from hzero.1),
      polyOf_zero (show polyOf g = 0 from hzero.2)] at hnorm
  have single (q v : ℂ) (l : ℝ) (hc : ContainsTest p u b q v l) :
      Q.eval q = (‖Q.eval q‖ : ℂ) * r q ∧
      l * ‖Q.eval q‖ ≤ (conj (v*r q) * P.eval q).re := by
    obtain ⟨i, rfl, rfl, rfl⟩ := hc
    exact ⟨hphase i, by simpa only [add_zero] using htest i⟩
  have seg (q v : ℂ) (lo hi : ℝ) (hv : ‖v‖ = 1) (hc : Covers p u b q v lo hi) :
      (conj v * P.eval q * conj (Q.eval q)).im = 0 ∧
      (0 < lo → (P.eval q = 0 ↔ Q.eval q = 0)) ∧
      (lo = 1 → hi = 1 → P.eval q = v * Q.eval q) := by
    obtain ⟨h1,h2,h3,h4⟩ := hc
    exact compass hv (hr q) (single _ _ _ h1).1 (single _ _ _ h1).2 (single _ _ _ h2).2
      (by simpa only [zero_mul] using (single _ _ _ h3).2)
      (by simpa only [zero_mul] using (single _ _ _ h4).2)
  obtain ⟨Z, hZ, hc, hcover⟩ := frame.phases
  refine rigid_split ha (polyOf_degree f) (polyOf_degree g) hn hZ hc ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨v,lo,hi,t,hv,hlo,_,ht⟩ := hcover q hq
    exact (seg q v lo hi hv ht).2.1 hlo
  · intro q hq
    obtain ⟨v,lo,hi,t,hv,_,hprod,ht⟩ := hcover q hq
    have hm : conj ((t : ℂ)*v) * P.eval q * conj (Q.eval q) =
        (t : ℂ) * (conj v * P.eval q * conj (Q.eval q)) := by
      rw [map_mul, Complex.conj_ofReal]
      ring
    change (conj _ * P.eval q * conj (Q.eval q)).im = 0
    rw [hprod, hm, Complex.im_ofReal_mul, (seg q v lo hi hv ht).1, mul_zero]
  · simpa only [one_mul] using (seg 1 1 1 1 norm_one frame.one).2.2 rfl rfl
  · exact (seg _ _ 1 1 (by simp [norm_pow]) frame.neg).2.2 rfl rfl

end Hinf
end

/-! ## Projection at a peak center -/

section
open scoped ComplexConjugate
namespace Hinf

/-- Transfer a fit at a peak center to a half-plane inequality at its nominal site.
The denominator need not be bounded away from zero at the nominal site. -/
theorem project_center {P Q Pw Qw G u r : ℂ} {b M ε : ℝ}
    (hM : 1 ≤ M) (he : 0 < ε) (he1 : ε ≤ 1) (hu : ‖u‖=1) (hr : ‖r‖=1)
    (hQr : Q = (‖Q‖ : ℂ) * r) (hQ : ‖Q‖ ≤ M)
    (hdP : ‖P - Pw‖ ≤ M * (8*ε^5)) (hdQ : ‖Q - Qw‖ ≤ M * (8*ε^5))
    (hG : ‖G‖ ≤ 3)
    (hpeak : ‖G - ((1 + ε^2*b - ε^3 : ℝ):ℂ) * u‖ ≤ 2*(ε^2)^2)
    (hfit : ‖G * Qw - (↑(ε^2):ℂ) * Pw‖ ≤ ‖Qw‖) :
    b * ‖Q‖ ≤ (conj (u*r) * P).re + 64*M*ε := by
  let L := 1 + ε^2*b - ε^3
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hQw : ‖Qw‖ ≤ ‖Q‖ + M * (8*ε^5) := by
    have t := norm_sub_le_norm_sub_add_norm_sub Qw Q 0
    rw [sub_zero, sub_zero, norm_sub_rev Qw Q] at t
    linarith only [hdQ, t]
  have hGQ : ‖G * (Q - Qw)‖ ≤ 3 * (M * (8*ε^5)) := by
    rw [norm_mul]
    exact mul_le_mul hG hdQ (norm_nonneg _) (by positivity)
  have hsP : ‖(↑(ε^2):ℂ) * (Pw - P)‖ ≤ 1 * (M * (8*ε^5)) := by
    rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg ε), norm_sub_rev Pw P]
    exact mul_le_mul (pow_le_one₀ he.le he1) hdP (norm_nonneg _) zero_le_one
  have hLQ : ‖((L:ℂ) * u - G) * Q‖ ≤ 2*(ε^2)^2 * M := by
    rw [norm_mul, norm_sub_rev _ G]
    exact mul_le_mul hpeak hQ (norm_nonneg _) (by positivity)
  have heq : (L:ℂ)*u*Q - (↑(ε^2):ℂ)*P =
      (G * Qw - (↑(ε^2):ℂ) * Pw) + G*(Q - Qw) + (↑(ε^2):ℂ)*(Pw-P) +
        ((L:ℂ)*u - G)*Q := by ring
  have herr : ‖(L:ℂ)*u*Q - (↑(ε^2):ℂ)*P‖ ≤ ‖Q‖ + 40*M*ε^5 + 2*M*ε^4 := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (hfit.trans hQw) hGQ)) hsP)) hLQ).trans ?_
    exact le_of_eq (by ring)
  have hur : ‖u*r‖ = 1 := by rw [norm_mul, hu, hr, mul_one]
  have hur' : conj (u*r) * (u*r) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hur, one_pow, Complex.ofReal_one]
  have hre : (conj (u*r) * ((L:ℂ)*u*Q - (↑(ε^2):ℂ)*P)).re =
      L*‖Q‖ - ε^2 * (conj (u*r)*P).re := by
    have ha : conj (u*r) * ((L:ℂ)*u*Q) = (L:ℂ) * (‖Q‖ : ℂ) := by
      calc
        _ = (L:ℂ) * (‖Q‖ : ℂ) * (conj (u*r) * (u*r)) := by
          conv_lhs => rw [hQr]
          ring
        _ = _ := by rw [hur', mul_one]
    rw [mul_sub, ha, mul_left_comm (conj (u*r)) (↑(ε^2):ℂ), Complex.sub_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hproj := Complex.re_le_norm (conj (u*r) * ((L:ℂ)*u*Q - (↑(ε^2):ℂ)*P))
  rw [hre, norm_mul, Complex.norm_conj, hur, one_mul] at hproj
  have h := hproj.trans herr
  dsimp only [L] at h
  have h5 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one he.le he1 (show 3 ≤ (5:ℕ) by decide)) hM0
  have h4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one he.le he1 (show 3 ≤ (4:ℕ) by decide)) hM0
  have h3 := mul_le_mul_of_nonneg_right hQ (pow_nonneg he.le 3)
  apply le_of_mul_le_mul_left _ (pow_pos he 2)
  linarith only [h, h3, h4, h5, mul_nonneg hM0 (pow_nonneg he.le 3)]

end Hinf
end

/-! ## From any feasible fit to approximate tests -/

section
open Polynomial
open scoped ComplexConjugate
namespace Hinf
noncomputable section

private theorem fit_small {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε)
    (hsmall : ε * M^3 ≤ 1) : 10 * ε ≤ 1 ∧ 8 * M * ε ≤ 1 := by
  have hsq : 100*M ≤ M^2 := by nlinarith
  have hcub : 100*M^2 ≤ M^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg M)]
  have h8 : 8*M*ε ≤ 1 := by
    rw [mul_comm] at hsmall
    exact (mul_le_mul_of_nonneg_right (by linarith : 8*M ≤ M^3) he.le).trans hsmall
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : (10:ℝ) ≤ 8*M) he.le).trans h8, h8⟩

/-- At a center the dominant kernel is one. All other kernels obey the tail bound. -/
private theorem fit_peak {ι : Type} [Fintype ι]
    (w d u : ι → ℂ) (b : ι → ℝ)
    {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε) (hsmall : ε * M^3 ≤ 1)
    (hn : (Fintype.card ι : ℝ) ≤ M)
    (hw : ∀ i, ‖w i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ε^5 ≤ ‖w i - w j‖)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, |b i| ≤ M)
    (hround : ∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ (ε^2)^2)
    (i : ι) :
    ‖peakSum ε d w (w i)‖ ≤ 3 ∧
    ‖peakSum ε d w (w i) - (height ε (b i) : ℂ) * u i‖ ≤ 2*(ε^2)^2 := by
  obtain ⟨he10, he8⟩ := fit_small hM he hsmall
  have hM0 : 0 ≤ M := by linarith
  have he1 : ε ≤ 1 := by linarith
  have he3 : ε^3 ≤ ε := by
    simpa using (pow_le_pow_of_le_one he.le he1 (show 1 ≤ (3 : ℕ) by decide))
  have he4 : (ε^2)^2 ≤ ε := by
    rw [← pow_mul]
    simpa using (pow_le_pow_of_le_one he.le he1 (show 1 ≤ (2*2 : ℕ) by decide))
  have hsize (j : ι) : ‖(height ε (b j) : ℂ) * u j‖ ≤ 3/2 := by
    rw [norm_mul, hu j, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have low := mul_le_mul_of_nonneg_left (abs_le.mp (hb j)).1 (sq_nonneg ε)
    have high := mul_le_mul_of_nonneg_left (abs_le.mp (hb j)).2 (sq_nonneg ε)
    have sm : ε^2*M ≤ ε*M :=
      mul_le_mul_of_nonneg_right (by nlinarith : ε^2 ≤ ε) hM0
    unfold height
    rw [abs_le]
    constructor <;> linarith only [low, high, sm, he8, he10, he3, pow_pos he 3]
  have hd (j : ι) : ‖d j‖ ≤ 2 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (d j) ((height ε (b j) : ℂ) * u j) 0
    rw [sub_zero, sub_zero] at ht
    linarith only [ht, hsize j, hround j, he4, he10]
  let k := fun j => kernel (ε^12) (w j) (w i)
  have hcenter : k i = 1 := kernel_center (pow_pos he 12) (hw i)
  have hki : ‖k i‖ ≤ 1 := by simp [hcenter]
  have hrest (j : ι) (hne : j ≠ i) : ‖k j‖ ≤ 4 * ε^7 :=
    other_kernel he he1 (hw j) (hw i) (hsep i j (Ne.symm hne))
      (by rw [sub_self, norm_zero]; exact norm_nonneg _)
  have hcount : (Fintype.card ι : ℝ) * (2*(4*ε^7)) ≤ (ε^2)^2 := by
    calc
      _ ≤ M * (2*(4*ε^7)) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (8*M*ε^3) * (ε^2)^2 := by ring
      _ ≤ 1 * (ε^2)^2 := by
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ 8*M)).trans he8) (by positivity)
      _ = _ := one_mul _
  have hleak := sum_tail i d k _ (by positivity : 0 ≤ 4*ε^7) hd hki hrest (hround i) hcount
  rw [hcenter, mul_one] at hleak
  refine ⟨?_, hleak⟩
  have ht := norm_sub_le_norm_sub_add_norm_sub (peakSum ε d w (w i))
    ((height ε (b i) : ℂ) * u i) 0
  rw [sub_zero, sub_zero] at ht
  exact ht.trans ((add_le_add hleak (hsize i)).trans (by linarith only [he4, he10]))

/-- A global rational fit gives normalized polynomial coefficients and one
denominator phase at each test site, shared by all tests at that site. -/
theorem fit_tests {m : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (p w d u : ι → ℂ) (b : ι → ℝ)
    {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε) (hsmall : ε * M^3 ≤ 1)
    (hn : (Fintype.card ι : ℝ) ≤ M)
    (hp : ∀ i, ‖p i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ε^5 ≤ ‖w i - w j‖)
    (hoff : ∀ i, ‖w i - p i‖ ≤ 8*ε^5)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, |b i| ≤ M)
    (hround : ∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ (ε^2)^2)
    (hdeg : (m+1:ℝ)^2 ≤ M) {P Q : ℂ[X]}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hQnz : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0)
    (hfit : ∀ z : ℂ, ‖z‖ = 1 → ‖peakSum ε d w z - P.eval z / Q.eval z‖ ≤ 1) :
    ∃ f g : Fin (m+1) → ℂ, ‖(f,g)‖ = 1 ∧ ∃ r : ℂ → ℂ, (∀ z, ‖r z‖ = 1) ∧
      (∀ i, (polyOf g).eval (p i) = (‖(polyOf g).eval (p i)‖ : ℂ) * r (p i)) ∧
      ∀ i, b i * ‖(polyOf g).eval (p i)‖ ≤
        (conj (u i*r (p i)) * (polyOf f).eval (p i)).re + 64*M*ε := by
  have hM0 : 0 ≤ M := by linarith
  have he1 : ε ≤ 1 := by linarith only [(fit_small hM he hsmall).1]
  have hQ0 : Q ≠ 0 := by
    intro h
    exact hQnz 0 (by simp) (by simp [h])
  have hscale : (↑(ε^2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos he 2).ne'
  have hscaled : (C (↑(ε^2) : ℂ) * Q).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    simpa only [natDegree_C, zero_add] using hQ
  obtain ⟨f, g, hfg, c, _, hf, hg⟩ :=
    polyOf_normalize hP hscaled (mul_ne_zero (C_ne_zero.mpr hscale) hQ0)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice
    (fun z : ℂ => phase_exists ((polyOf g).eval z))
  refine ⟨f, g, hfg, r, fun z => (hr z).1, fun i => (hr (p i)).2, ?_⟩
  intro i
  have hbound : ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 := by
    rw [← max_le_iff]
    exact hfg.le
  have hvar (a : Fin (m+1) → ℂ) (ha : ‖a‖ ≤ 1) :
      ‖(polyOf a).eval (p i) - (polyOf a).eval (w i)‖ ≤ M * (8*ε^5) := by
    apply (polyOf_lip ha (hp i) (hw i)).trans
    rw [norm_sub_rev]
    exact mul_le_mul hdeg (hoff i) (norm_nonneg _) hM0
  obtain ⟨hG, hpeak⟩ := fit_peak w d u b hM he hsmall hn hw hsep hu hb hround i
  refine project_center (by linarith : 1 ≤ M) he he1 (hu i) (hr (p i)).1 (hr (p i)).2
    ((polyOf_norm hbound.2 (hp i)).trans hdeg)
    (hvar f hbound.1) (hvar g hbound.2) hG hpeak ?_
  have heq : peakSum ε d w (w i) * (polyOf g).eval (w i) -
      (↑(ε^2) : ℂ) * (polyOf f).eval (w i) =
      (peakSum ε d w (w i) - P.eval (w i) / Q.eval (w i)) * (polyOf g).eval (w i) := by
    rw [hf, hg, sub_mul]
    simp only [eval_mul, eval_C]
    rw [← mul_assoc c, ← mul_assoc (P.eval (w i) / Q.eval (w i)), mul_right_comm
      (P.eval (w i) / Q.eval (w i)), div_mul_cancel₀ _ (hQnz _ (hw i).le)]
    ring
  rw [heq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hfit _ (hw i))

end
end Hinf
end

/-! ## The rational split model has exact degree -/

section
open Polynomial
namespace Hinf

/-- Every coefficient of this complex polynomial is a rational number. -/
def RatCoeffs (P : ℂ[X]) : Prop := ∀ k, ∃ x : ℚ, P.coeff k = (x : ℂ)

theorem RatCoeffs.of_map {P : ℂ[X]} (R : ℚ[X]) (hr : R.map (Rat.castHom ℂ) = P) :
    RatCoeffs P := by
  intro k
  exact ⟨R.coeff k, by rw [← hr, coeff_map]; rfl⟩

/-- The split model with rational data has rational coefficients and exact reduced degree m.
Every finite numerator zero is in the open disk, while the denominator has
no zero even on the closed disk. -/
theorem model_rat_degree {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (har : ∀ i, ∃ x : ℚ, a i = (x : ℝ))
    (I : Finset (Fin m)) (s : ℂ) (hs : s ≠ 0) (hsr : ∃ x : ℚ, s = (x : ℂ)) :
    ∃ P Q : ℂ[X], RatCoeffs P ∧ RatCoeffs Q ∧
    P.natDegree = m ∧ Q.natDegree ≤ m ∧ IsCoprime P Q ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z / Q.eval z = s * splitModel a I z := by
  let t : Fin m → ℂ := fun i => (shift (a i) : ℂ)
  have gap (i : Fin m) : 1 - t i ≠ 0 := by
    unfold t
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.mpr (shift_range (ha i)).2).ne'
  let P : ℂ[X] := C s * ((∏ i ∈ I, (X - C (t i))) * (∏ i ∈ Iᶜ, X * C (1 - t i)))
  let Q : ℂ[X] := (∏ i ∈ I, C (1 - t i)) * (∏ i ∈ Iᶜ, (1 - C (t i) * X))
  have hQ (z : ℂ) (hz : ‖z‖ ≤ 1) : Q.eval z ≠ 0 := by
    simp only [Q, eval_mul, eval_prod, eval_C, eval_X, eval_sub, eval_one]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => gap i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => B_den (ha i) hz))
  have hP (z : ℂ) (hz : ¬ ‖z‖ ≤ 1) : P.eval z ≠ 0 := by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hz' (i : Fin m) : z - t i ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      apply hz
      rw [h, show t i = (shift (a i) : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (shift_range (ha i)).1]
      exact (shift_range (ha i)).2.le
    simp only [P, eval_mul, eval_prod, eval_C, eval_X, eval_sub]
    exact mul_ne_zero hs (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hz' i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero hz0 (gap i))))
  have hc : I.card + Iᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  -- Lift the same product formulas from polynomials over ℚ.
  obtain ⟨r, hr⟩ := hsr
  let b (i : Fin m) : ℚ := (har i).choose
  let u (i : Fin m) : ℚ := (b i - 1) / (b i + 1)
  have hu (i : Fin m) : Rat.castHom ℂ (u i) = t i := by
    change (u i : ℂ) = (shift (a i) : ℂ)
    have hb : a i = (b i : ℝ) := (har i).choose_spec
    unfold u
    rw [← Complex.ofReal_ratCast, hb, shift, Rat.cast_div, Rat.cast_sub,
      Rat.cast_add, Rat.cast_one]
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, hQ, ?_⟩
  · apply RatCoeffs.of_map (C r * ((∏ i ∈ I, (X - C (u i))) *
      (∏ i ∈ Iᶜ, X * C (1 - u i))))
    simp only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, _root_.map_sub, _root_.map_one, hu, hr]
    rfl
  · apply RatCoeffs.of_map ((∏ i ∈ I, C (1 - u i)) *
      (∏ i ∈ Iᶜ, (1 - C (u i) * X)))
    simp only [Q, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, _root_.map_sub,
      _root_.map_one, hu]
  · have d (i : Fin m) : (X * C (1 - t i)).natDegree = 1 := by
      rw [natDegree_mul_C (gap i), natDegree_X]
    have h₁ : ∀ i ∈ I, X - C (t i) ≠ 0 := fun i _ =>
      ne_zero_of_natDegree_gt (show 0 < (X - C (t i)).natDegree by simp)
    have h₂ : ∀ i ∈ Iᶜ, X * C (1 - t i) ≠ 0 := fun i _ =>
      ne_zero_of_natDegree_gt (show 0 < (X * C (1 - t i)).natDegree by rw [d]; decide)
    unfold P
    rw [natDegree_C_mul hs, natDegree_mul (Finset.prod_ne_zero_iff.mpr h₁)
      (Finset.prod_ne_zero_iff.mpr h₂), natDegree_prod _ _ h₁, natDegree_prod _ _ h₂]
    simp only [natDegree_X_sub_C, d, Finset.sum_const, smul_eq_mul, mul_one, hc]
  · unfold Q
    apply le_trans natDegree_mul_le
    apply le_trans _ hc.le
    apply Nat.add_le_add
    · apply le_trans (natDegree_prod_le _ _)
      simp
    · apply le_trans (natDegree_prod_le _ _)
      suffices h : ∀ i ∈ Iᶜ, (1 - C (t i) * X).natDegree ≤ 1 by
        simpa using Finset.sum_le_card_nsmul Iᶜ _ 1 h
      intro i _
      apply le_trans (natDegree_sub_le _ _)
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  · apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P Q).mpr
    intro z
    change P.eval z ≠ 0 ∨ Q.eval z ≠ 0
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inr (hQ z hz)
    · exact Or.inl (hP z hz)
  · intro z _
    simp only [P, Q, eval_mul, eval_prod, eval_C, eval_X, eval_sub, eval_one,
      splitModel, F, B, Finset.prod_div_distrib, t]
    rw [mul_div_assoc, mul_div_mul_comm]

end Hinf
end

/-! ## Equivalence for a general family of tests -/

section
open Polynomial
namespace Hinf

/-- A complex, stable model of degree at most m meets the unit threshold.
Requiring a pole-free representation allows cancellation before this test. -/
def Fits (m : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ 1

/-- A rational-coefficient, reduced model of exact degree m with a uniform margin. -/
def StrictFit (m : ℕ) (ε : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], RatCoeffs P ∧ RatCoeffs Q ∧ P.natDegree = m ∧ Q.natDegree ≤ m ∧
    IsCoprime P Q ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖G z - P.eval z / Q.eval z‖ ≤ 1 - ε^3/2

theorem strict_fits {m : ℕ} {G : ℂ → ℂ} {ε : ℝ} (he : 0 < ε)
    (h : StrictFit m ε G) : Fits m G := by
  obtain ⟨P,Q,_,_,hP,hQ,_,hn,hfit⟩ := h
  exact ⟨P,Q,hP.le,hQ,hn,fun z hz =>
    (hfit z hz).trans (sub_le_self _ (by positivity))⟩

/-- A fixed system of geometric and numerical bounds used for both directions. -/
structure Bounds {m : ℕ} {ι : Type} [Fintype ι]
    (a : Fin m → ℝ) (b : ι → ℝ) (M : ℝ) : Prop where
  large : 100 ≤ M
  mass : weight a ≤ M
  variation : (m : ℝ) * weight a ≤ M
  count : (Fintype.card ι : ℝ) ≤ M
  order : (m+1:ℝ)^2 ≤ M
  offsets : ∀ i, |b i| ≤ M

theorem bounds_exist {m : ℕ} {ι : Type} [Fintype ι] (a : Fin m → ℝ) (b : ι → ℝ) :
    ∃ M : ℝ, Bounds a b M := by
  let K := ∑ i, |b i|
  refine ⟨max 100 (max (weight a) (max ((m:ℝ)*weight a)
    (max (Fintype.card ι : ℝ) (max ((m+1:ℝ)^2) K)))), ?_⟩
  have h (i : ι) : |b i| ≤ K :=
    Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  constructor
  all_goals first | intro i; exact (h i).trans (by simp only [le_max_iff, le_refl, or_true]) |
    simp only [le_max_iff, le_refl, true_or, or_true]

/-- Isolate the only use of a tolerance for the converse. Any certified tolerance
t for the finite tests suffices if 64 M ε ≤ t. All other bounds are explicit. -/
theorem reduction_at_gap {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (har : ∀ i, ∃ x : ℚ, a i = (x : ℝ))
    {ι : Type} [Fintype ι] [Nonempty ι] {p u : ι → ℂ} {b : ι → ℝ}
    (frame : Frame a p u b) {M : ℝ} (bound : Bounds a b M)
    {t : ℝ} (gap : passes p u b m t → Split a)
    {ε : ℝ} (he : 0 < ε) (her : ∃ x : ℚ, ε = (x : ℝ))
    (hsmall : ε * M^3 ≤ 1) (hgap : 64*M*ε ≤ t)
    (w d : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ε^5 ≤ ‖w i - w j‖)
    (hoff : ∀ i, ‖w i - p i‖ ≤ 8*ε^5)
    (hround : ∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ (ε^2)^2) :
    (Split a ↔ Fits m (peakSum ε d w)) ∧
    (Split a ↔ StrictFit m ε (peakSum ε d w)) := by
  have fwd : Split a → StrictFit m ε (peakSum ε d w) := by
    rintro ⟨I, hi⟩
    have hr : ∃ x : ℚ, ((ε^2:ℝ) : ℂ) = (x:ℂ) := by
      obtain ⟨x,rfl⟩ := her
      exact ⟨x^2, by push_cast; rfl⟩
    obtain ⟨P,Q,hpr,hqr,hP,hQ,hcop,hden,heval⟩ :=
      model_rat_degree ha har I (↑(ε^2) : ℂ) (by exact_mod_cast (pow_pos he 2).ne') hr
    refine ⟨P,Q,hpr,hqr,hP,hQ,hcop,hden,?_⟩
    intro z hz
    rw [heval z hz.le]
    exact forward_error a ha I hi p w d u b bound.large he hsmall bound.mass bound.variation
      bound.count frame.site hw hsep hoff frame.unit bound.offsets hround frame.valid z hz
  have rev : Fits m (peakSum ε d w) → Split a := by
    rintro ⟨P,Q,hP,hQ,hn,hfit⟩
    obtain ⟨f,g,hfg,r,hr,hphase,htest⟩ := fit_tests p w d u b bound.large he hsmall
      bound.count frame.site hw hsep hoff frame.unit bound.offsets hround bound.order hP hQ hn hfit
    exact gap ⟨f,g,hfg,r,hr,hphase,fun i => (htest i).trans (add_le_add_left hgap _)⟩
  exact ⟨⟨fun h => strict_fits he (fwd h), rev⟩, ⟨fwd, fun h => rev (strict_fits he h)⟩⟩

/-- For each fixed instance, every sufficiently small rational width works, for
every choice of separated centers and every allowed rounding of the weights. -/
theorem frame_equivalence {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (har : ∀ i, ∃ x : ℚ, a i = (x : ℝ))
    {ι : Type} [Fintype ι] [Nonempty ι] {p u : ι → ℂ} {b : ι → ℝ}
    (frame : Frame a p u b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) ≤ δ →
      ∀ w d : ι → ℂ, (∀ i, ‖w i‖ = 1) →
      (∀ i j, i ≠ j → (ε:ℝ)^5 ≤ ‖w i - w j‖) →
      (∀ i, ‖w i - p i‖ ≤ 8*(ε:ℝ)^5) →
      (∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ ((ε:ℝ)^2)^2) →
      (Split a ↔ Fits m (peakSum ε d w)) ∧
      (Split a ↔ StrictFit m ε (peakSum ε d w)) := by
  obtain ⟨M, hM⟩ := bounds_exist a b
  have hm : 0 < M := by linarith [hM.large]
  obtain ⟨t, ht, hclosed⟩ := compact_gap p u b m
  refine ⟨min (1/M^3) (t/(64*M)), by positivity, ?_⟩
  intro ε he hδ
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  exact reduction_at_gap ha har frame hM (fun h => tests_split ha frame (hclosed h))
    he ⟨ε,rfl⟩ ((le_div_iff₀ (by positivity : 0 < M^3)).mp h₁)
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 64*M)).mp h₂)

end Hinf
end

/-! ## Choosing the four tests at each site -/

section
open scoped ComplexConjugate
namespace Hinf

noncomputable section

/-- The inward normals to the four half-planes defining a radial segment. -/
private def frameDir (v : ℂ) (k : Fin 4) : ℂ :=
  if k = 0 then v else if k = 1 then -v else
    if k = 2 then Complex.I * v else -(Complex.I * v)

private def frameVal (lo hi : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then lo else if k = 1 then -hi else 0

private lemma frameDir_unit {v : ℂ} (hv : ‖v‖ = 1) (k : Fin 4) : ‖frameDir v k‖ = 1 := by
  unfold frameDir
  split_ifs <;> simp only [norm_neg, norm_mul, Complex.norm_I, hv, one_mul]

private lemma frameDir_valid {x v : ℂ} {lo hi : ℝ} (hv : ‖v‖ = 1)
    (hx : ∃ t : ℝ, lo ≤ t ∧ t ≤ hi ∧ x = (t : ℂ) * v) (k : Fin 4) :
    frameVal lo hi k ≤ (conj (frameDir v k) * x).re := by
  obtain ⟨t, ht, ht', rfl⟩ := hx
  have h : conj v * ((t : ℂ) * v) = t := by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hv, one_pow, Complex.ofReal_one, mul_one]
  have hperp : (conj (Complex.I*v) * ((t : ℂ) * v)).re = 0 := by
    rw [map_mul, mul_assoc, h, Complex.conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re, Complex.ofReal_im, neg_zero, neg_zero]
  unfold frameVal frameDir
  split_ifs <;> simp only [map_neg, neg_mul, Complex.neg_re, h, Complex.ofReal_re,
    hperp, neg_zero, neg_le_neg_iff, le_refl, ht, ht']

/-- The tests generated by one collection of sites. We keep the phase
condition at every site so that another collection can be added by reflection. -/
structure SiteTests {m : ℕ} {ι : Type} (a : Fin m → ℝ) (Z : Finset ℂ)
    (p u : ι → ℂ) (b : ι → ℝ) : Prop where
  site : ∀ i, ‖p i‖ = 1
  unit : ∀ i, ‖u i‖ = 1
  valid : ∀ i v, siteSet a (p i) v → b i ≤ (conj (u i)*v).re
  one : Covers p u b 1 1 1 1
  neg : Covers p u b (-1) ((-1 : ℂ)^m) 1 1
  phases : ∀ q ∈ Z, ∃ (v : ℂ) (lo hi t : ℝ), ‖v‖ = 1 ∧ 0 < lo ∧
    (∏ i, (q - (shift (a i) : ℂ))) = (t : ℂ)*v ∧ Covers p u b q v lo hi

/-- The product whose phase determines the direction at a nonreal site. -/
def siteProduct {m : ℕ} (a : Fin m → ℝ) (q : ℂ) : ℂ :=
  ∏ i, (q - (shift (a i) : ℂ))

def siteDirection {m : ℕ} (a : Fin m → ℝ) (q : ℂ) : ℂ :=
  if q = 1 ∨ q = -1 then q^m else siteProduct a q / (‖siteProduct a q‖ : ℂ)

def siteLo {m : ℕ} (a : Fin m → ℝ) (q : ℂ) : ℝ :=
  if q = 1 ∨ q = -1 then 1 else ‖siteProduct a q‖ / (weight a)^2

def siteHi {m : ℕ} (a : Fin m → ℝ) (q : ℂ) : ℝ :=
  if q = 1 ∨ q = -1 then 1 else ‖siteProduct a q‖ * (weight a)^2

def testDirection {m : ℕ} (a : Fin m → ℝ) (q : ℂ) (k : Fin 4) : ℂ :=
  frameDir (siteDirection a q) k

def testBound {m : ℕ} (a : Fin m → ℝ) (q : ℂ) (k : Fin 4) : ℝ :=
  frameVal (siteLo a q) (siteHi a q) k

theorem siteProduct_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {q : ℂ} (hq : ‖q‖ = 1) : 0 < ‖siteProduct a q‖ := by
  apply norm_pos_iff.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ h
  rw [sub_eq_zero.mp h, Complex.norm_of_nonneg (shift_range (ha i)).1] at hq
  exact (shift_range (ha i)).2.ne hq

theorem siteCovers {m : ℕ} (a : Fin m → ℝ) (S : Finset ℂ) (q : ℂ) (hq : q ∈ S) :
    Covers (fun i : ↥S × Fin 4 => i.1.val)
      (fun i => testDirection a i.1.val i.2) (fun i => testBound a i.1.val i.2)
      q (siteDirection a q) (siteLo a q) (siteHi a q) := by
  exact ⟨⟨(⟨q,hq⟩,0),rfl,rfl,rfl⟩, ⟨(⟨q,hq⟩,1),rfl,rfl,rfl⟩,
      ⟨(⟨q,hq⟩,2),rfl,rfl,rfl⟩, ⟨(⟨q,hq⟩,3),rfl,rfl,rfl⟩⟩

/-- Use four normals at every prescribed site, including the two endpoints.
The angular direction is chosen once per site and is independent of the split. -/
theorem explicit_tests {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (Z : Finset ℂ) (hZ : ∀ q ∈ Z, ‖q‖ = 1)
    (hend : ∀ q ∈ Z, q ≠ 1 ∧ q ≠ -1) :
    SiteTests a Z (fun i : ↥(insert 1 (insert (-1) Z)) × Fin 4 => i.1.val)
      (fun i => testDirection a i.1.val i.2) (fun i => testBound a i.1.val i.2) := by
  let S := insert (1 : ℂ) (insert (-1) Z)
  have hS (q : ℂ) (hq : q ∈ S) : ‖q‖ = 1 := by
    simp only [S, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hq
    · exact norm_one
    · rw [norm_neg, norm_one]
    · exact hZ q hq
  let R := siteProduct a
  have hR (q : ℂ) (hq : q ∈ S) : 0 < ‖R q‖ := siteProduct_pos ha (hS q hq)
  have hA : 0 < (weight a)^2 := by
    apply pow_pos
    unfold weight
    exact Finset.prod_pos fun i _ => by linarith [ha i]
  have hscale (q : ℂ) (hq : q ∈ S) : R q = (‖R q‖ : ℂ) * (R q / (‖R q‖ : ℂ)) := by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hR q hq).ne')]
  let V := siteDirection a
  let L := siteLo a
  let H := siteHi a
  have hV (q : ℂ) (hq : q ∈ S) : ‖V q‖ = 1 := by
    unfold V siteDirection
    split
    · rw [norm_pow, hS q hq, one_pow]
    · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (hR q hq).ne']
  have hsite (q x : ℂ) (hq : q ∈ S) (hx : siteSet a q x) :
      ∃ t : ℝ, L q ≤ t ∧ t ≤ H q ∧ x = (t : ℂ) * V q := by
    unfold siteSet at hx
    by_cases h : q = 1 ∨ q = -1
    · rw [if_pos h] at hx
      exact ⟨1, by simp [L, siteLo, h], by simp [H, siteHi, h], by simp [V, siteDirection, h, hx]⟩
    · rw [if_neg h] at hx
      obtain ⟨s, hs, hs', hx⟩ := hx
      refine ⟨‖R q‖ * s, ?_, ?_, ?_⟩
      · simp only [L, siteLo, if_neg h]
        rw [div_le_iff₀ hA, mul_assoc]
        exact le_mul_of_one_le_right (norm_nonneg _) hs
      · simp only [H, siteHi, if_neg h]
        exact mul_le_mul_of_nonneg_left hs' (norm_nonneg _)
      · change x = (s : ℂ) * R q at hx
        simp only [V, siteDirection, if_neg h]
        rw [hx, Complex.ofReal_mul]
        conv_lhs => rw [hscale q hq]
        ring
  let u : ↥S × Fin 4 → ℂ := fun i => frameDir (V i.1.val) i.2
  let b : ↥S × Fin 4 → ℝ := fun i => frameVal (L i.1.val) (H i.1.val) i.2
  have hcov (q : ℂ) (hq : q ∈ S) :
      Covers (fun i : ↥S × Fin 4 => i.1.val) u b q (V q) (L q) (H q) := by
    exact siteCovers a S q hq
  constructor
  · exact fun i => hS _ i.1.property
  · exact fun i => frameDir_unit (hV _ i.1.property) _
  · exact fun i x hx => frameDir_valid (hV _ i.1.property) (hsite _ x i.1.property hx) _
  · simpa only [V, L, H, siteDirection, siteLo, siteHi, true_or, if_true, one_pow] using hcov 1 (by simp [S])
  · simpa only [V, L, H, siteDirection, siteLo, siteHi, or_true, if_true] using hcov (-1) (by simp [S])
  · intro q hq
    have hs : q ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
    have hnot : ¬(q = 1 ∨ q = -1) := not_or.mpr (hend q hq)
    refine ⟨V q, L q, H q, ‖R q‖, hV q hs, ?_, ?_, hcov q hs⟩
    · simp only [L, siteLo, if_neg hnot]
      exact div_pos (hR q hs) hA
    · simp only [V, siteDirection, if_neg hnot]
      exact hscale q hs

theorem build_tests {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (Z : Finset ℂ) (hZ : ∀ q ∈ Z, ‖q‖ = 1)
    (hend : ∀ q ∈ Z, q ≠ 1 ∧ q ≠ -1) :
    ∃ (u : (↥(insert 1 (insert (-1) Z)) × Fin 4) → ℂ)
      (b : (↥(insert 1 (insert (-1) Z)) × Fin 4) → ℝ),
      SiteTests a Z (fun i => i.1.val) u b := by
  exact ⟨_, _, explicit_tests ha Z hZ hend⟩

/-- With more than 4m nonreal sites, the unreflected tests form a frame. -/
theorem build_frame {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    (Z : Finset ℂ) (hZ : ∀ q ∈ Z, ‖q‖ = 1) (hcard : 4*m < Z.card)
    (hend : ∀ q ∈ Z, q ≠ 1 ∧ q ≠ -1) :
    ∃ (u : (↥(insert 1 (insert (-1) Z)) × Fin 4) → ℂ)
      (b : (↥(insert 1 (insert (-1) Z)) × Fin 4) → ℝ),
      Frame a (fun i => i.1.val) u b := by
  obtain ⟨u, b, ht⟩ := build_tests ha Z hZ hend
  exact ⟨u, b, ht.site, ht.unit, ht.valid, ht.one, ht.neg, Z, hZ, hcard, ht.phases⟩

end
end Hinf
end

/-! ## Reflection of the constraints and coefficients -/

section
open scoped ComplexConjugate
namespace Hinf

/-- Pair each entry with its complex conjugate. -/
noncomputable def mirror {ι : Type} (v : ι → ℂ) (i : ι × Bool) : ℂ :=
  if i.2 then conj (v i.1) else v i.1

theorem mirror_site {m : ℕ} {a : Fin m → ℝ} {p v : ℂ}
    (hv : siteSet a (conj p) v) : siteSet a p (conj v) := by
  have he : conj p = 1 ∨ conj p = -1 ↔ p = 1 ∨ p = -1 := by
    constructor <;> rintro (h | h)
    · left; simpa using congrArg (starRingEnd ℂ) h
    · right; simpa using congrArg (starRingEnd ℂ) h
    · simp [h]
    · simp [h]
  unfold siteSet at hv ⊢
  simp only [he] at hv
  by_cases hend : p = 1 ∨ p = -1
  · rw [if_pos hend] at hv ⊢
    rw [hv, map_pow, starRingEnd_self_apply]
  · rw [if_neg hend] at hv ⊢
    obtain ⟨t, hlo, hhi, ht⟩ := hv
    refine ⟨t, hlo, hhi, ?_⟩
    simp only [ht, map_mul, Complex.conj_ofReal, map_prod, map_sub, starRingEnd_self_apply]

theorem mirror_covers {ι : Type} {p u : ι → ℂ} {b : ι → ℝ}
    {q v : ℂ} {lo hi : ℝ} (hc : Covers p u b q v lo hi) :
    Covers (mirror p) (mirror u) (fun i => b i.1) q v lo hi := by
  have copy {z : ℂ} {l : ℝ} (h : ContainsTest p u b q z l) :
      ContainsTest (mirror p) (mirror u) (fun i => b i.1) q z l := by
    obtain ⟨i, hi⟩ := h
    exact ⟨(i, false), hi⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  exact ⟨copy h₁, copy h₂, copy h₃, copy h₄⟩

/-- The original half-plane tests are retained. Their reflected copies
are valid because conjugation preserves every endpoint and radial segment. -/
theorem mirror_frame {m : ℕ} {a : Fin m → ℝ} {ι : Type}
    {p u : ι → ℂ} {b : ι → ℝ} (h : Frame a p u b) :
    Frame a (mirror p) (mirror u) (fun i => b i.1) := by
  refine ⟨?_, ?_, ?_, mirror_covers h.one, mirror_covers h.neg, ?_⟩
  · rintro ⟨i, _ | _⟩ <;> simp [mirror, h.site]
  · rintro ⟨i, _ | _⟩ <;> simp [mirror, h.unit]
  · rintro ⟨i, _ | _⟩ v hv
    · exact h.valid i v hv
    · have ht := h.valid i (conj v) (mirror_site hv)
      rw [← map_mul, Complex.conj_re] at ht
      simpa only [mirror, if_true, starRingEnd_self_apply] using ht
  · obtain ⟨Z, hZ, hn, ht⟩ := h.phases
    refine ⟨Z, hZ, hn, ?_⟩
    intro q hq
    obtain ⟨v, lo, hi, t, hv, hlo, he, hc⟩ := ht q hq
    exact ⟨v, lo, hi, t, hv, hlo, he, mirror_covers hc⟩

theorem mirror_round {ι : Type} {u d : ι → ℂ} {b : ι → ℝ} {ε : ℝ}
    (h : ∀ i, ‖d i - (height ε (b i) : ℂ) * u i‖ ≤ (ε^2)^2) :
    ∀ i, ‖mirror d i - (height ε (b i.1) : ℂ) * mirror u i‖ ≤ (ε^2)^2 := by
  rintro ⟨i, _ | _⟩
  · exact h i
  · have hi := h i
    rw [← Complex.norm_conj, map_sub, map_mul, Complex.conj_ofReal] at hi
    exact hi

end Hinf
end

/-! ## Cayley points -/

section
open scoped ComplexConjugate
namespace Hinf
noncomputable section

/-- Cayley parametrization of the unit circle, omitting the point -1. -/
def cayley (t : ℝ) : ℂ := (1 + (t:ℂ)*Complex.I)/(1 - (t:ℂ)*Complex.I)

theorem cayley_den (t : ℝ) : 1 - (t:ℂ)*Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh

theorem cayley_unit (t : ℝ) : ‖cayley t‖ = 1 := by
  have hc : conj (1 - (t:ℂ)*Complex.I) = 1 + (t:ℂ)*Complex.I := by simp
  rw [cayley, norm_div, ← hc, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (cayley_den t))]

theorem cayley_injective : Function.Injective cayley := by
  intro s t h
  rw [cayley, cayley, div_eq_div_iff (cayley_den s) (cayley_den t)] at h
  have hh := congrArg Complex.im h
  simp at hh
  linarith

theorem cayley_ne_neg_one (t : ℝ) : cayley t ≠ -1 := by
  intro h
  rw [cayley, div_eq_iff (cayley_den t)] at h
  have hh := congrArg Complex.re h
  norm_num at hh

/-- Positive integer parameters give sufficiently many distinct rational
points on the circle, all away from both endpoints. -/
theorem sites_exist (m : ℕ) :
    ∃ Z : Finset ℂ, (∀ q ∈ Z, ‖q‖ = 1) ∧ Z.card = 4*m+1 ∧
      (∀ q ∈ Z, q ≠ 1 ∧ q ≠ -1) ∧ (∀ q ∈ Z, ∃ r : ℚ, q = cayley r) := by
  classical
  let f : ℕ → ℂ := fun i => cayley ((i : ℝ) + 1)
  have hf : Function.Injective f := by
    intro i j h
    have hh : (i : ℝ) + 1 = (j : ℝ) + 1 := cayley_injective h
    exact_mod_cast add_right_cancel hh
  refine ⟨(Finset.range (4*m+1)).image f, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact cayley_unit _
  · rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨?_, cayley_ne_neg_one _⟩
    intro h
    have h0 : cayley 0 = 1 := by simp [cayley]
    have h1 : (i : ℝ) + 1 = 0 := cayley_injective (h.trans h0.symm)
    exact (by positivity : (0 : ℝ) < i + 1).ne' h1
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(i : ℚ) + 1, by simp [f]⟩

end
end Hinf
end

/-! ## A reduced realization of the target -/

section
/-! A reduced stable polynomial realization of the peak sum. -/

open Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Hinf

/-- The linear denominator associated with one center. -/
def peakLinear (ε : ℝ) (w : ℂ) : ℂ[X] :=
  1 - C ((1 - ((ε^12 : ℝ) : ℂ)) * conj w) * X

variable {ι : Type} [Fintype ι]

/-- The product of all linear denominators. -/
def peakDen (ε : ℝ) (w : ι → ℂ) : ℂ[X] :=
  ∏ i, peakLinear ε (w i)

/-- Clearing the denominators leaves out the factor of the current summand. -/
def peakNum (ε : ℝ) (d w : ι → ℂ) : ℂ[X] := by
  classical
  exact ∑ i, C (d i * ((ε^12 : ℝ) : ℂ)) *
    ∏ j ∈ Finset.univ.erase i, peakLinear ε (w j)

theorem peakLinear_eval (ε : ℝ) (w z : ℂ) :
    (peakLinear ε w).eval z = 1 - (1 - ((ε^12 : ℝ) : ℂ)) * (conj w * z) := by
  rw [peakLinear, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_assoc]

private theorem linear_coeff_ne {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    1 - ((ε^12 : ℝ) : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (pow_lt_one₀ he.le he1 (by decide))).ne'

omit [Fintype ι] in
private theorem peak_prod_degree {ε : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) (s : Finset ι) :
    (∏ j ∈ s, peakLinear ε (w j)).natDegree = s.card := by
  have lin : ∀ i, (peakLinear ε (w i)).natDegree = 1 := by
    intro i
    have hw0 : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hcoef : (1 - ((ε^12 : ℝ) : ℂ)) * conj (w i) ≠ 0 :=
      mul_ne_zero (linear_coeff_ne he he1) (star_ne_zero.mpr hw0)
    rw [peakLinear, natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X _ hcoef]
    rw [natDegree_one, natDegree_C_mul_X _ hcoef]
    decide
  have hn : ∀ i ∈ s, peakLinear ε (w i) ≠ 0 := by
    intro i _
    exact ne_zero_of_natDegree_gt (n := 0) (by rw [lin]; decide)
  rw [natDegree_prod _ _ hn]
  simp [lin]

/-- Distinct centers cannot give a shared zero of two linear factors. -/
private theorem peak_center_unique {ε : ℝ} (he : 0 < ε) (he1 : ε < 1)
    {x y z : ℂ} (hx : (peakLinear ε x).eval z = 0)
    (hy : (peakLinear ε y).eval z = 0) : x = y := by
  rw [peakLinear_eval, sub_eq_zero] at hx hy
  have hz : z ≠ 0 := by
    intro hz
    simp [hz] at hx
  exact star_injective (mul_right_cancel₀ hz
    (mul_left_cancel₀ (linear_coeff_ne he he1) (hx.symm.trans hy)))

/-- At a pole only one numerator summand survives, and it is nonzero. -/
theorem peak_coprime (w d : ι → ℂ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hwi : Function.Injective w) (hd : ∀ i, d i ≠ 0) :
    IsCoprime (peakNum ε d w) (peakDen ε w) := by
  classical
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  rw [coe_aeval_eq_eval]
  by_cases hden : (peakDen ε w).eval z = 0
  · left
    rw [peakDen, eval_prod, Finset.prod_eq_zero_iff] at hden
    obtain ⟨i, hi, hzi⟩ := hden
    rw [peakNum, eval_finset_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero (mul_ne_zero (hd i) (Complex.ofReal_ne_zero.mpr
        (pow_ne_zero _ he.ne'))) (Finset.prod_ne_zero_iff.mpr ?_)
      intro j hj hzj
      exact (Finset.mem_erase.mp hj).1 (hwi (peak_center_unique he he1 hzj hzi))
    · intro j _ hji
      rw [eval_mul, eval_prod]
      have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hij hzi)
  · exact Or.inr hden

/-- The explicit reduced representation, including its exact denominator degree. -/
theorem target_degree_spec (w d : ι → ℂ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hw : ∀ i, ‖w i‖ = 1) (hwi : Function.Injective w) (hd : ∀ i, d i ≠ 0) :
    (peakNum ε d w).natDegree ≤ Fintype.card ι ∧
    (peakDen ε w).natDegree = Fintype.card ι ∧
    IsCoprime (peakNum ε d w) (peakDen ε w) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → (peakDen ε w).eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → (peakNum ε d w).eval z / (peakDen ε w).eval z = peakSum ε d w z := by
  classical
  have hlin : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ i, (peakLinear ε (w i)).eval z ≠ 0 := by
    intro z hz i
    rw [peakLinear_eval]
    exact kernel_den_ne_zero (pow_pos he _) (pow_le_one₀ he.le he1.le) (hw i) hz
  refine ⟨?_, ?_, peak_coprime w d he he1 hwi hd, ?_, ?_⟩
  · unfold peakNum
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [peak_prod_degree he he1 w hw]
    exact Finset.card_le_univ _
  · rw [peakDen, peak_prod_degree he he1 w hw, Finset.card_univ]
  · intro z hz
    rw [peakDen, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hlin z hz i)
  · intro z hz
    rw [peakNum, peakDen, eval_finset_sum, eval_prod, Finset.sum_div, peakSum]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : ∏ j ∈ Finset.univ.erase i, (peakLinear ε (w j)).eval z ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hlin z hz j)
    rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase _ _ hi,
      mul_div_mul_right _ _ hn, peakLinear_eval, mul_div_assoc, kernel]

theorem target_degree (w d : ι → ℂ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hw : ∀ i, ‖w i‖ = 1) (hwi : Function.Injective w) (hd : ∀ i, d i ≠ 0) :
    ∃ P Q : ℂ[X], P.natDegree ≤ Fintype.card ι ∧ Q.natDegree = Fintype.card ι ∧
      IsCoprime P Q ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z / Q.eval z = peakSum ε d w z :=
  ⟨peakNum ε d w, peakDen ε w, target_degree_spec w d he he1 hw hwi hd⟩

end Hinf
end
end

/-! ## Rational complex coordinates -/

section
open scoped ComplexConjugate
namespace Hinf
noncomputable section

/-- A complex number whose real and imaginary parts are both rational. -/
def GaussianRat (z : ℂ) : Prop :=
  ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ) * Complex.I

namespace GaussianRat

variable {z w : ℂ}

theorem rat (x : ℚ) : GaussianRat (x : ℂ) :=
  ⟨x, 0, by simp⟩

theorem real_rat (x : ℚ) : GaussianRat ((x : ℝ) : ℂ) := by
  rw [Complex.ofReal_ratCast]
  exact rat x

theorem zero : GaussianRat 0 := ⟨0, 0, by simp⟩

theorem one : GaussianRat 1 := ⟨1, 0, by simp⟩

theorem I : GaussianRat Complex.I := ⟨0, 1, by simp⟩

theorem add (hz : GaussianRat z) (hw : GaussianRat w) : GaussianRat (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a+c, b+d, by push_cast; ring⟩

theorem neg (hz : GaussianRat z) : GaussianRat (-z) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨-a, -b, by push_cast; ring⟩

theorem sub (hz : GaussianRat z) (hw : GaussianRat w) : GaussianRat (z - w) := by
  rw [sub_eq_add_neg]
  exact hz.add hw.neg

theorem mul (hz : GaussianRat z) (hw : GaussianRat w) : GaussianRat (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a*c - b*d, a*d + b*c, ?_⟩
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem inv (hz : GaussianRat z) : GaussianRat z⁻¹ := by
  obtain ⟨a, b, rfl⟩ := hz
  refine ⟨a / (a*a + b*b), -b / (a*a + b*b), ?_⟩
  apply Complex.ext <;> simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ratCast_re,
    Complex.ratCast_im] <;> simp

theorem div (hz : GaussianRat z) (hw : GaussianRat w) : GaussianRat (z / w) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw.inv

theorem pow (hz : GaussianRat z) (n : ℕ) : GaussianRat (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem «conj» (hz : GaussianRat z) : GaussianRat (conj z) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨a, -b, by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, GaussianRat (f i)) :
    GaussianRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, GaussianRat (f i)) :
    GaussianRat (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end GaussianRat

theorem cayley_rat (x : ℚ) : GaussianRat (cayley x) := by
  have h := (GaussianRat.real_rat x).mul GaussianRat.I
  exact (GaussianRat.one.add h).div (GaussianRat.one.sub h)

private theorem exists_nonzero_rat_btwn {a b : ℝ} (hab : a < b) :
    ∃ x : ℚ, a < (x : ℝ) ∧ (x : ℝ) < b ∧ (x : ℝ) ≠ 0 := by
  obtain ⟨x, hax, hxb⟩ := exists_rat_btwn hab
  by_cases h : (x : ℝ) = 0
  · obtain ⟨y, hxy, hyb⟩ := exists_rat_btwn hxb
    exact ⟨y, hax.trans hxy, hyb, (h ▸ hxy : 0 < (y : ℝ)).ne'⟩
  · exact ⟨x, hax, hxb, h⟩

/-- Approximate a complex weight within the given tolerance. A nonzero real
part guarantees that clearing the denominators retains every pole. -/
theorem round_exists (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ d : ℂ, GaussianRat d ∧ d ≠ 0 ∧ ‖d - z‖ ≤ t := by
  obtain ⟨x, hx, hx', hx0⟩ := exists_nonzero_rat_btwn (lt_add_of_pos_right z.re (half_pos ht))
  obtain ⟨y, hy, hy'⟩ := exists_rat_btwn (lt_add_of_pos_right z.im (half_pos ht))
  let d : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hdx : d.re = (x : ℝ) := by simp [d]
  have hdy : d.im = (y : ℝ) := by simp [d]
  refine ⟨d, ⟨x, y, rfl⟩, ?_, ?_⟩
  · intro h
    exact hx0 (hdx.symm.trans (by rw [h, Complex.zero_re]))
  · apply (Complex.norm_le_abs_re_add_abs_im (d - z)).trans
    rw [Complex.sub_re, Complex.sub_im, hdx, hdy,
      abs_of_pos (sub_pos.mpr hx), abs_of_pos (sub_pos.mpr hy)]
    linarith

end
end Hinf
end

/-! ## The positive half of the sample sites -/

section
open scoped ComplexConjugate
namespace Hinf

/-- The nonreal sample sites before reflection. -/
noncomputable def positiveSites (m : ℕ) : Finset ℂ :=
  (Finset.range (2*m+1)).image (fun i : ℕ => cayley ((i : ℝ) + 1))

/-- The Cayley parameters 1 through 2m+1 give sites disjoint from their
reflections. Include both real endpoints when counting the original sites. -/
theorem positiveSites_spec (m : ℕ) :
    let Z := positiveSites m
    (insert 1 (insert (-1) Z)).card = 2*m+3 ∧
    (∀ q ∈ Z, ‖q‖ = 1) ∧ (∀ q ∈ Z, GaussianRat q) ∧
    (∀ q ∈ Z, q ≠ 1 ∧ q ≠ -1) ∧ 4*m < (Z ∪ Z.image (starRingEnd ℂ)).card := by
  classical
  let f : ℕ → ℂ := fun i => cayley ((i : ℝ) + 1)
  let Z := positiveSites m
  have hf : Function.Injective f := by
    intro i j h
    have hh : (i : ℝ) + 1 = (j : ℝ) + 1 := cayley_injective h
    exact_mod_cast add_right_cancel hh
  have hcard : Z.card = 2*m+1 := by
    unfold Z positiveSites
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  have hZ (q : ℂ) (hq : q ∈ Z) : ∃ x : ℚ, 0 < (x : ℝ) ∧ q = cayley x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(i:ℚ)+1, by positivity, by simp⟩
  have hne (q : ℂ) (hq : q ∈ Z) : q ≠ 1 ∧ q ≠ -1 := by
    obtain ⟨x, hx, rfl⟩ := hZ q hq
    refine ⟨?_, cayley_ne_neg_one _⟩
    intro h
    exact hx.ne' (cayley_injective (h.trans (show 1 = cayley 0 by simp [cayley])))
  have hdis : Disjoint Z (Z.image (starRingEnd ℂ)) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hq'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨x, hx, rfl⟩ := hZ r hr
    obtain ⟨y, hy, he⟩ := hZ _ hq
    have hc : conj (cayley x) = cayley (-(x : ℝ)) := by simp [cayley, sub_eq_add_neg]
    have he' := cayley_injective (hc.symm.trans he)
    linarith
  refine ⟨?_, ?_, ?_, hne, ?_⟩
  · have hp : (1 : ℂ) ∉ Z := fun h => (hne _ h).1 rfl
    have hn : (-1 : ℂ) ∉ Z := fun h => (hne _ h).2 rfl
    have hp' : (1 : ℂ) ∉ insert (-1) Z := by simp [hp]; norm_num
    rw [Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem hn, hcard]
  · intro q hq
    obtain ⟨x, _, rfl⟩ := hZ q hq
    exact cayley_unit _
  · intro q hq
    obtain ⟨x, _, rfl⟩ := hZ q hq
    exact cayley_rat x
  · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ (starRingEnd ℂ).injective,
      hcard]
    omega

theorem half_sites (m : ℕ) : ∃ Z : Finset ℂ,
    (insert 1 (insert (-1) Z)).card = 2*m+3 ∧
    (∀ q ∈ Z, ‖q‖ = 1) ∧ (∀ q ∈ Z, GaussianRat q) ∧
    (∀ q ∈ Z, q ≠ 1 ∧ q ≠ -1) ∧ 4*m < (Z ∪ Z.image (starRingEnd ℂ)).card :=
  ⟨positiveSites m, positiveSites_spec m⟩

end Hinf
end

/-! ## Reconstruction by reflection -/

section
open scoped ComplexConjugate
namespace Hinf

/-- Reflection exchanges the two perpendicular inequalities. -/
theorem reflected_covers {ι : Type} {p u : ι → ℂ} {b : ι → ℝ}
    {q v : ℂ} {lo hi : ℝ} (hc : Covers p u b q v lo hi) :
    Covers (mirror p) (mirror u) (fun i => b i.1) (conj q) (conj v) lo hi := by
  have copy {z : ℂ} {l : ℝ} (h : ContainsTest p u b q z l) :
      ContainsTest (mirror p) (mirror u) (fun i => b i.1) (conj q) (conj z) l := by
    obtain ⟨i, rfl, rfl, rfl⟩ := h
    exact ⟨(i, true), rfl, rfl, rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  refine ⟨copy h₁, ?_, ?_, ?_⟩
  · simpa only [map_neg] using copy h₂
  · simpa only [map_neg, map_mul, Complex.conj_I, neg_mul, neg_neg] using copy h₄
  · simpa only [map_mul, Complex.conj_I, neg_mul] using copy h₃

/-- Tests from a single semicircle suffice when their reflections supply
enough distinct points for the polynomial identity. -/
private theorem half_tests {m : ℕ} {a : Fin m → ℝ} {ι : Type}
    {p u : ι → ℂ} {b : ι → ℝ} {Z : Finset ℂ}
    (h : SiteTests a Z p u b) (hZ : ∀ q ∈ Z, ‖q‖ = 1)
    (hcard : 4*m < (Z ∪ Z.image (starRingEnd ℂ)).card) :
    Frame a (mirror p) (mirror u) (fun i => b i.1) := by
  refine ⟨?_, ?_, ?_, mirror_covers h.one, mirror_covers h.neg, ?_⟩
  · rintro ⟨i, _ | _⟩ <;> simp [mirror, h.site]
  · rintro ⟨i, _ | _⟩ <;> simp [mirror, h.unit]
  · rintro ⟨i, _ | _⟩ v hv
    · exact h.valid i v hv
    · have ht := h.valid i (conj v) (mirror_site hv)
      rw [← map_mul, Complex.conj_re] at ht
      simpa only [mirror, if_true, starRingEnd_self_apply] using ht
  · refine ⟨_, ?_, hcard, ?_⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hZ q hq
      · obtain ⟨q, hbase, rfl⟩ := Finset.mem_image.mp hq
        rw [Complex.norm_conj, hZ q hbase]
    · intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨v, lo, hi, t, hv, hlo, he, hc⟩ := h.phases q hq
        exact ⟨v, lo, hi, t, hv, hlo, he, mirror_covers hc⟩
      · obtain ⟨q, hbase, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨v, lo, hi, t, hv, hlo, he, hc⟩ := h.phases q hbase
        refine ⟨conj v, lo, hi, t, ?_, hlo, ?_, reflected_covers hc⟩
        · rw [Complex.norm_conj, hv]
        · simpa only [map_prod, map_sub, map_mul, Complex.conj_ofReal] using
            congrArg (starRingEnd ℂ) he

theorem paired_sites {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i) :
    let S := insert 1 (insert (-1) (positiveSites m))
    S.card = 2*m+3 ∧ (∀ q ∈ S, ‖q‖ = 1) ∧ (∀ q ∈ S, GaussianRat q) ∧
      Frame a (mirror (fun x : ↥S × Fin 4 => x.1.val))
        (mirror (fun i => testDirection a i.1.val i.2))
        (fun i => testBound a i.1.1.val i.1.2) := by
  obtain ⟨hsize, hZ, hrat, hend, hcard⟩ := positiveSites_spec m
  have ht := explicit_tests ha (positiveSites m) hZ hend
  refine ⟨hsize, ?_, ?_, half_tests ht hZ hcard⟩
  · intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hq
    · exact norm_one
    · rw [norm_neg, norm_one]
    · exact hZ q hq
  · intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hq
    · exact GaussianRat.one
    · exact GaussianRat.one.neg
    · exact hrat q hq

/-- There are four tests at each of the two endpoints and at each of the
2m+1 nonreal sites. Pairing them with their reflections gives 16m+24 tests. -/
theorem half_frame {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i) :
    ∃ (S : Finset ℂ) (u : (↥S × Fin 4) → ℂ) (b : (↥S × Fin 4) → ℝ),
      S.card = 2*m+3 ∧ (∀ q ∈ S, ‖q‖ = 1) ∧ (∀ q ∈ S, GaussianRat q) ∧
      Frame a (mirror (fun x : ↥S × Fin 4 => x.1.val)) (mirror u) (fun i => b i.1) := by
  exact ⟨insert 1 (insert (-1) (positiveSites m)), fun i => testDirection a i.1.val i.2,
    fun i => testBound a i.1.val i.2, paired_sites ha⟩

end Hinf
end

/-! ## The explicit sample sites, directions and thresholds -/

section
open scoped ComplexConjugate
namespace Hinf
noncomputable section

/-- Both endpoints and the images of 1 through 2m+1 under the Cayley map. -/
def sampleSites (m : ℕ) : Finset ℂ := insert 1 (insert (-1) (positiveSites m))

/-- At endpoints use q^m. Elsewhere normalize the product by its norm.
Each site contributes the four directions v, -v, iv and -iv. -/
def sampleDir {m : ℕ} (a : Fin m → ℝ) (i : ↥(sampleSites m) × Fin 4) : ℂ :=
  testDirection a i.1.val i.2

/-- The corresponding thresholds are the lower bound, the negative of the
upper bound, and two zeros for the transverse directions. -/
def sampleBound {m : ℕ} (a : Fin m → ℝ) (i : ↥(sampleSites m) × Fin 4) : ℝ :=
  testBound a i.1.val i.2

/-- The explicit sites, directions and bounds, together with their reflections,
give the required frame for every input. -/
theorem canonical_frame {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i) :
    (sampleSites m).card = 2*m+3 ∧ (∀ q ∈ sampleSites m, ‖q‖ = 1) ∧
    (∀ q ∈ sampleSites m, GaussianRat q) ∧
    Frame a (mirror (fun x : ↥(sampleSites m) × Fin 4 => x.1.val))
      (mirror (sampleDir a)) (fun i => sampleBound a i.1) :=
  paired_sites ha

/-- The formula for a radial segment gives admissible values including both
boundary values. At a real endpoint the segment consists of one point. -/
theorem site_segment {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {q : ℂ} (hq : ‖q‖ = 1) :
    ‖siteDirection a q‖ = 1 ∧ siteLo a q ≤ siteHi a q ∧
    ∀ x : ℝ, siteLo a q ≤ x → x ≤ siteHi a q →
      siteSet a q ((x : ℂ) * siteDirection a q) := by
  by_cases he : q = 1 ∨ q = -1
  · simp only [siteDirection, siteLo, siteHi, siteSet, if_pos he]
    refine ⟨by rw [norm_pow, hq, one_pow], le_rfl, ?_⟩
    intro x h₁ h₂
    rw [le_antisymm h₂ h₁, Complex.ofReal_one, one_mul]
  · have hp := siteProduct_pos ha hq
    have hw : 1 ≤ weight a := by
      have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ))
        (g := fun i => a i + 1) (fun _ _ => zero_le_one) (fun i _ => by change (1 : ℝ) ≤ a i + 1; linarith [ha i])
      simpa [weight] using h
    have hw₂ : 1 ≤ (weight a)^2 := one_le_pow₀ hw
    simp only [siteDirection, siteLo, siteHi, siteSet, if_neg he]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hp.ne']
    · exact (div_le_self hp.le hw₂).trans (le_mul_of_one_le_right hp.le hw₂)
    · intro x h₁ h₂
      refine ⟨x / ‖siteProduct a q‖, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, le_div_iff₀ hp, one_mul]
        exact (div_le_iff₀ (zero_lt_one.trans_le hw₂)).mp h₁
      · rw [div_le_iff₀ hp, mul_comm]
        exact h₂
      · rw [Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc]
        rfl

/-- Each site, including each conjugate site, has all four tests for a
nonempty segment of admissible values. -/
theorem canonical_covers {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i) :
    ∀ q ∈ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ),
      ∃ (v : ℂ) (lo hi : ℝ), ‖v‖ = 1 ∧ lo ≤ hi ∧
        Covers (mirror (fun x : ↥(sampleSites m) × Fin 4 => x.1.val))
          (mirror (sampleDir a)) (fun i => sampleBound a i.1) q v lo hi ∧
        ∀ x : ℝ, lo ≤ x → x ≤ hi → siteSet a q ((x : ℂ) * v) := by
  have hunit := (canonical_frame ha).2.1
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨hu, hl, hs⟩ := site_segment ha (hunit q hq)
    exact ⟨_, _, _, hu, hl, mirror_covers (siteCovers a _ q hq), hs⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hu, hl, hs⟩ := site_segment ha (hunit p hp)
    refine ⟨conj (siteDirection a p), _, _, ?_, hl, reflected_covers (siteCovers a _ p hp), ?_⟩
    · rw [Complex.norm_conj, hu]
    · intro x h₁ h₂
      have hv : siteSet a (conj (conj p)) ((x : ℂ) * siteDirection a p) := by
        rw [starRingEnd_self_apply]
        exact hs x h₁ h₂
      simpa only [map_mul, Complex.conj_ofReal] using mirror_site hv

end
end Hinf
end

/-! ## Dyadic rounding with a nonzero weight -/

section
namespace Hinf
noncomputable section

/-- Use the upper endpoint only when the lower endpoint is zero. -/
private def nonzeroFloor (x : ℝ) : ℤ := if ⌊x⌋ = 0 then 1 else ⌊x⌋

private theorem nonzeroFloor_ne (x : ℝ) : nonzeroFloor x ≠ 0 := by
  unfold nonzeroFloor
  split
  · exact one_ne_zero
  · assumption

private theorem nonzeroFloor_error (x : ℝ) : |(nonzeroFloor x : ℝ) - x| ≤ 1 := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  unfold nonzeroFloor
  split
  · rename_i h
    rw [h, Int.cast_zero] at hl hu
    rw [Int.cast_one, abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

private def gridScale (n : ℕ) : ℝ := 2^(4*n+2)

/-- Round each coordinate down on the dyadic grid, except that a zero
real numerator is replaced by one. -/
def gridRound (n : ℕ) (z : ℂ) : ℂ :=
  (((nonzeroFloor (gridScale n * z.re) : ℝ) / gridScale n : ℝ) : ℂ) +
    (((⌊gridScale n * z.im⌋ : ℝ) / gridScale n : ℝ) : ℂ) * Complex.I

theorem gridRound_grid (n : ℕ) (z : ℂ) :
    ∃ x y : ℤ, gridRound n z = ((x:ℂ) + (y:ℂ)*Complex.I)/2^(4*n+2) := by
  refine ⟨nonzeroFloor (gridScale n * z.re), ⌊gridScale n * z.im⌋, ?_⟩
  unfold gridRound gridScale
  push_cast
  rw [add_div, div_mul_eq_mul_div]

private theorem grid_error {s x : ℝ} {k : ℤ} (hs : 0 < s)
    (h : |(k:ℝ) - s * x| ≤ 1) : |(k:ℝ) / s - x| ≤ 1 / s := by
  rw [div_sub' hs.ne', abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right h hs.le

private theorem gridScale_bound (n : ℕ) :
    1 / gridScale n + 1 / gridScale n ≤ (((((1:ℚ)/2)^n : ℚ) : ℝ)^2)^2 := by
  push_cast
  unfold gridScale
  rw [← add_div, pow_add, mul_comm 4 n, pow_mul, one_div_pow, div_pow, div_pow,
    one_pow, one_pow, ← pow_mul ((2:ℝ)^n) 2 2]
  have h : (0:ℝ) < (2^n)^4 := by positivity
  rw [div_le_div_iff₀ (by positivity) h]
  linarith

/-- For ε = 2⁻ⁿ the dyadic grid has mesh ε⁴/4. Rounding a complex weight
on this grid gives nonzero rational data within ε⁴ of the ideal weight. -/
theorem gridRound_spec (n : ℕ) (z : ℂ) :
    GaussianRat (gridRound n z) ∧ gridRound n z ≠ 0 ∧
      ‖gridRound n z - z‖ ≤ (((((1:ℚ)/2)^n : ℚ) : ℝ)^2)^2 := by
  have hs : 0 < gridScale n := by unfold gridScale; positivity
  have hx : (gridRound n z).re =
      (nonzeroFloor (gridScale n * z.re) : ℝ) / gridScale n := by simp [gridRound]
  have hy : (gridRound n z).im =
      (⌊gridScale n * z.im⌋ : ℝ) / gridScale n := by simp [gridRound]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, y, h⟩ := gridRound_grid n z
    refine ⟨(x:ℚ) / 2^(4*n+2), (y:ℚ) / 2^(4*n+2), ?_⟩
    rw [h]
    push_cast
    rw [add_div, div_mul_eq_mul_div]
  · intro h
    rw [h, Complex.zero_re] at hx
    exact (div_ne_zero (Int.cast_ne_zero.mpr (nonzeroFloor_ne _)) hs.ne') hx.symm
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re, Complex.sub_im, hx, hy]
    refine le_trans (add_le_add (grid_error hs (nonzeroFloor_error _)) (grid_error hs ?_))
      (gridScale_bound n)
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le (gridScale n * z.im),
      Int.lt_floor_add_one (gridScale n * z.im)]

end
end Hinf
end

/-! ## Reality of the target coefficients -/

section
open Polynomial
open scoped ComplexConjugate

namespace Hinf

private def swapPair (ι : Type) : Equiv.Perm (ι × Bool) where
  toFun i := (i.1, !i.2)
  invFun i := (i.1, !i.2)
  left_inv := by rintro ⟨i, _ | _⟩ <;> rfl
  right_inv := by rintro ⟨i, _ | _⟩ <;> rfl

private theorem conj_mirror {ι : Type} (v : ι → ℂ) (i : ι × Bool) :
    conj (mirror v i) = mirror v (swapPair ι i) := by
  rcases i with ⟨i, _ | _⟩ <;> simp [mirror, swapPair]

/-- Complex conjugation permutes the factors in the denominator and the
summands of the cleared numerator. This fixes every coefficient. -/
theorem mirror_poly {ι : Type} [Fintype ι] (w d : ι → ℂ) (ε : ℝ) :
    (∀ k, conj ((peakNum ε (mirror d) (mirror w)).coeff k) =
      (peakNum ε (mirror d) (mirror w)).coeff k) ∧
    (∀ k, conj ((peakDen ε (mirror w)).coeff k) = (peakDen ε (mirror w)).coeff k) := by
  classical
  have hlin (i : ι × Bool) :
      (peakLinear ε (mirror w i)).map (starRingEnd ℂ) =
        peakLinear ε (mirror w (swapPair ι i)) := by
    rw [peakLinear, peakLinear, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      _root_.map_mul, _root_.map_sub, _root_.map_one, Complex.conj_ofReal, conj_mirror]
  have hnum : (peakNum ε (mirror d) (mirror w)).map (starRingEnd ℂ) =
      peakNum ε (mirror d) (mirror w) := by
    rw [peakNum, Polynomial.map_sum]
    apply Finset.sum_equiv (swapPair ι) (by simp)
    intro i _
    rw [Polynomial.map_mul, Polynomial.map_C, _root_.map_mul, Complex.conj_ofReal,
      conj_mirror, Polynomial.map_prod]
    congr 1
    exact Finset.prod_equiv (swapPair ι) (by simp) fun j _ => hlin j
  have hden : (peakDen ε (mirror w)).map (starRingEnd ℂ) = peakDen ε (mirror w) := by
    rw [peakDen, Polynomial.map_prod]
    exact Finset.prod_equiv (swapPair ι) (by simp) fun i _ => hlin i
  constructor
  · intro k
    rw [← coeff_map, hnum]
  · intro k
    rw [← coeff_map, hden]

end Hinf
end

/-! ## Closure of the target coefficients under rational operations -/

section
/-! The displayed target polynomials have coefficients in ℚ(i). -/

open Polynomial
namespace Hinf

private theorem gaussian_coeff_one (n : ℕ) :
    GaussianRat ((1 : ℂ[X]).coeff n) := by
  rw [coeff_one]
  split
  · exact GaussianRat.one
  · exact GaussianRat.zero

private theorem gaussian_coeff_mul (P Q : ℂ[X])
    (hp : ∀ k, GaussianRat (P.coeff k)) (hq : ∀ k, GaussianRat (Q.coeff k)) :
    ∀ k, GaussianRat ((P * Q).coeff k) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_induction _ GaussianRat (fun _ _ hx hy => hx.add hy) GaussianRat.zero
    (fun ij _ => (hp ij.1).mul (hq ij.2))

/-- Rational widths and Gaussian-rational centers and weights suffice for both polynomials. -/
theorem target_rat {ι : Type} [Fintype ι] (w d : ι → ℂ) (ε : ℚ)
    (hw : ∀ i, GaussianRat (w i)) (hd : ∀ i, GaussianRat (d i)) :
    (∀ k, GaussianRat ((peakNum (ε : ℝ) d w).coeff k)) ∧
    (∀ k, GaussianRat ((peakDen (ε : ℝ) w).coeff k)) := by
  classical
  have hρ : GaussianRat (((ε : ℝ)^12 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact (GaussianRat.real_rat ε).pow 12
  have hprod (s : Finset ι) :
      ∀ k, GaussianRat ((∏ i ∈ s, peakLinear (ε : ℝ) (w i)).coeff k) := by
    refine Finset.prod_induction _ (fun P : ℂ[X] => ∀ k, GaussianRat (P.coeff k))
      gaussian_coeff_mul gaussian_coeff_one ?_
    intro i _ k
    rw [peakLinear, coeff_sub, coeff_C_mul_X]
    apply (gaussian_coeff_one k).sub
    split
    · exact (GaussianRat.one.sub hρ).mul (hw i).conj
    · exact GaussianRat.zero
  refine ⟨?_, hprod Finset.univ⟩
  intro k
  rw [peakNum, finset_sum_coeff]
  refine Finset.sum_induction _ GaussianRat (fun _ _ hx hy => hx.add hy) GaussianRat.zero ?_
  intro i _
  rw [coeff_C_mul]
  exact ((hd i).mul hρ).mul (hprod (Finset.univ.erase i) k)

end Hinf
end

/-! ## Moving centers and separation -/

section
namespace Hinf
noncomputable section

/-- Four nearby kernel centers for each test site. -/
def centers (S : Finset ℂ) (ε : ℝ) (i : ↥S × Fin 4) : ℂ :=
  i.1.val * cayley (((i.2.val:ℝ)+1)*ε^5)

/-- The chord length in the Cayley parametrization, with denominators cleared. -/
theorem cayley_chord (t s : ℝ) :
    ‖cayley t - cayley s‖ *
      (‖1 - (t:ℂ)*Complex.I‖ * ‖1 - (s:ℂ)*Complex.I‖) = 2 * |t-s| := by
  have heq : (cayley t - cayley s) *
      ((1 - (t:ℂ)*Complex.I) * (1 - (s:ℂ)*Complex.I)) =
      (↑(2*(t-s)) : ℂ) * Complex.I := by
    rw [cayley, cayley, div_sub_div _ _ (cayley_den t) (cayley_den s),
      div_mul_cancel₀ _ (mul_ne_zero (cayley_den t) (cayley_den s))]
    push_cast
    ring
  rw [← norm_mul, ← norm_mul, heq, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cayley_offset (t : ℝ) (ht : 0 ≤ t) : ‖cayley t - 1‖ ≤ 2*t := by
  have hden : 1 ≤ ‖1 - (t:ℂ)*Complex.I‖ := by
    simpa using Complex.re_le_norm (1 - (t:ℂ)*Complex.I)
  have heq := cayley_chord t 0
  rw [show cayley 0 = 1 by simp [cayley], Complex.ofReal_zero, zero_mul, sub_zero,
    norm_one, mul_one, sub_zero, abs_of_nonneg ht] at heq
  exact (le_mul_of_one_le_right (norm_nonneg _) hden).trans_eq heq

theorem cayley_sep {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hs : 0 ≤ s) (hs' : s ≤ 1/4) : |t-s| ≤ ‖cayley t - cayley s‖ := by
  have hd (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/4) : ‖1 - (v:ℂ)*Complex.I‖ ≤ 5/4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hv]
    linarith
  have hprod : ‖1 - (t:ℂ)*Complex.I‖ * ‖1 - (s:ℂ)*Complex.I‖ ≤ 2 :=
    (mul_le_mul (hd t ht ht') (hd s hs hs') (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left hprod (norm_nonneg (cayley t - cayley s))
  rw [cayley_chord] at h
  linarith only [h]

theorem centers_gap (S : Finset ℂ) :
    ∃ D : ℝ, 0 < D ∧ ∀ p q : ↥S, p ≠ q → D ≤ ‖p.val - q.val‖ := by
  classical
  let T := (S ×ˢ S).filter (fun x => x.1 ≠ x.2)
  have hmem (p q : ↥S) (hne : p ≠ q) : (p.val, q.val) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.property, q.property⟩,
      fun h => hne (Subtype.ext h)⟩
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image T (fun x => ‖x.1 - x.2‖) hT
    have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
    exact ⟨‖x.1 - x.2‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne),
      fun p q hpq => hmin (p.val, q.val) (hmem p q hpq)⟩
  · exact ⟨1, one_pos, fun p q hpq => (hT ⟨_, hmem p q hpq⟩).elim⟩

theorem centers_at (S : Finset ℂ) (hS : ∀ q ∈ S, ‖q‖ = 1)
    {ε : ℝ} (he : 0 < ε) (he16 : ε ≤ 1/16)
    (hgap : ∀ p q : ↥S, p ≠ q → 17*ε ≤ ‖p.val - q.val‖) :
      (∀ i, ‖centers S ε i‖ = 1) ∧
      (∀ i j, i ≠ j → ε^5 ≤ ‖centers S ε i - centers S ε j‖) ∧
      (∀ i, ‖centers S ε i - i.1.val‖ ≤ 8*ε^5) := by
  have he5 : ε^5 ≤ ε := by
    simpa using pow_le_pow_of_le_one he.le (by linarith : ε ≤ 1) (show 1 ≤ (5:ℕ) by decide)
  let t (j : Fin 4) : ℝ := ((j.val:ℝ)+1)*ε^5
  have ht (j : Fin 4) : 0 ≤ t j := by unfold t; positivity
  have ht4 (j : Fin 4) : t j ≤ 4*ε^5 := by
    have hj : (j.val:ℝ) + 1 ≤ 4 := by exact_mod_cast j.isLt
    exact mul_le_mul_of_nonneg_right hj (pow_pos he 5).le
  have ht' (j : Fin 4) : t j ≤ 1/4 := by linarith only [ht4 j, he5, he16]
  have hunit (i : ↥S × Fin 4) : ‖i.1.val‖ = 1 := hS _ i.1.property
  have hoff (i : ↥S × Fin 4) : ‖centers S ε i - i.1.val‖ ≤ 8*ε^5 := by
    rw [centers, ← mul_sub_one, norm_mul, hunit i, one_mul]
    exact (cayley_offset _ (ht i.2)).trans (by linarith only [ht4 i.2])
  refine ⟨fun i => ?_, ?_, hoff⟩
  · rw [centers, norm_mul, hunit i, cayley_unit, one_mul]
  intro i j hij
  by_cases hs : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext hs h)
    have hd : 1 ≤ |(i.2.val:ℝ) - (j.2.val:ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h|h
      · have h' : (i.2.val:ℝ) + 1 ≤ j.2.val := by exact_mod_cast Nat.succ_le_of_lt h
        exact le_trans (by linarith only [h']) (neg_le_abs _)
      · have h' : (j.2.val:ℝ) + 1 ≤ i.2.val := by exact_mod_cast Nat.succ_le_of_lt h
        exact le_trans (by linarith only [h']) (le_abs_self _)
    rw [centers, centers, hs, ← mul_sub, norm_mul, hunit j, one_mul]
    apply le_trans _ (cayley_sep (ht i.2) (ht' i.2) (ht j.2) (ht' j.2))
    unfold t
    rw [← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_pos (pow_pos he 5)]
    exact le_mul_of_one_le_left (pow_pos he 5).le hd
  · have h1 := norm_sub_le_norm_sub_add_norm_sub i.1.val (centers S ε i) j.1.val
    rw [norm_sub_rev i.1.val (centers S ε i)] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (centers S ε i) (centers S ε j) j.1.val
    linarith only [hgap _ _ hs, h1, h2, hoff i, hoff j, he5]

theorem centers_spec (S : Finset ℂ) (hS : ∀ q ∈ S, ‖q‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ i, ‖centers S ε i‖ = 1) ∧
      (∀ i j, i ≠ j → ε^5 ≤ ‖centers S ε i - centers S ε j‖) ∧
      (∀ i, ‖centers S ε i - i.1.val‖ ≤ 8*ε^5) := by
  obtain ⟨D, hD, hgap⟩ := centers_gap S
  refine ⟨min (1/16) (D/17), lt_min (by norm_num) (by positivity), ?_⟩
  intro ε he hsmall
  obtain ⟨he16, heD⟩ := le_min_iff.mp hsmall
  refine centers_at S hS he he16 ?_
  intro p q hpq
  exact (show 17*ε ≤ D by linarith only [heD]).trans (hgap p q hpq)

end
end Hinf
end

/-! ## Rational coefficients for both target polynomials -/

section
open Polynomial
open scoped ComplexConjugate

namespace Hinf

/-- A coefficient in ℚ(i) fixed by conjugation is rational. -/
private theorem rational_fixed {P : ℂ[X]} (hg : ∀ k, GaussianRat (P.coeff k))
    (hc : ∀ k, conj (P.coeff k) = P.coeff k) : RatCoeffs P := by
  intro k
  obtain ⟨x, y, h⟩ := hg k
  refine ⟨x, Complex.ext ?_ ?_⟩
  · simp [h]
  · rw [Complex.conj_eq_iff_im.mp (hc k), Complex.ratCast_im]

private theorem mirror_gaussian {ι : Type} {v : ι → ℂ} (h : ∀ i, GaussianRat (v i)) :
    ∀ i, GaussianRat (mirror v i) := by
  rintro ⟨i, _ | _⟩
  · exact h i
  · exact (h i).conj

/-- Each offset center stays in ℚ(i). Pairing the centers and weights
with their conjugates gives numerator and denominator in ℚ[X]. -/
theorem rational_peaks {S : Finset ℂ} (hS : ∀ q ∈ S, GaussianRat q)
    {d : (↥S × Fin 4) → ℂ} (hd : ∀ i, GaussianRat (d i)) (ε : ℚ) :
    RatCoeffs (peakNum (ε:ℝ) (mirror d) (mirror (centers S ε))) ∧
    RatCoeffs (peakDen (ε:ℝ) (mirror (centers S ε))) := by
  have hw (i : ↥S × Fin 4) : GaussianRat (centers S ε i) := by
    unfold centers
    apply (hS _ i.1.property).mul
    have hy := cayley_rat (((i.2.val : ℚ) + 1) * ε^5)
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_pow] at hy
    exact hy
  obtain ⟨hg₁, hg₂⟩ := target_rat _ _ ε (mirror_gaussian hw) (mirror_gaussian hd)
  obtain ⟨hc₁, hc₂⟩ := mirror_poly (centers S ε) d ε
  exact ⟨rational_fixed hg₁ hc₁, rational_fixed hg₂ hc₂⟩

end Hinf
end

/-! ## Separating the reflected centers -/

section
open scoped ComplexConjugate
namespace Hinf
noncomputable section

/-- At a shared nominal site the reflected parameters have opposite signs.
A coarse bound on the two denominators already gives the required gap. -/
private theorem reflected_chord {e t s : ℝ} (he : 0 < e)
    (ht : e ≤ t) (ht' : t ≤ 1) (hs : e ≤ s) (hs' : s ≤ 1) :
    e ≤ ‖cayley t - conj (cayley s)‖ := by
  have hc : conj (cayley s) = cayley (-s) := by simp [cayley, sub_eq_add_neg]
  rw [hc]
  have hd (v : ℝ) (hv : |v| ≤ 1) : ‖1 - (v:ℂ)*Complex.I‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hv]
  have hd1 := hd t (by rw [abs_of_pos (he.trans_le ht)]; exact ht')
  have hd2 := hd (-s) (by rw [abs_neg, abs_of_pos (he.trans_le hs)]; exact hs')
  have hprod := mul_le_mul hd1 hd2 (norm_nonneg _) (by norm_num)
  have h := mul_le_mul_of_nonneg_left hprod (norm_nonneg (cayley t - cayley (-s)))
  rw [cayley_chord, abs_of_pos (by linarith only [he, ht, hs] : 0 < t - -s)] at h
  linarith only [h, ht, hs]

theorem mirror_centers_at (S : Finset ℂ) (hS : ∀ q ∈ S, ‖q‖ = 1)
    {ε : ℝ} (he : 0 < ε) (hsmall : ε ≤ 1/16)
    (hsep : ∀ p ∈ S ∪ S.image (starRingEnd ℂ), ∀ q ∈ S ∪ S.image (starRingEnd ℂ),
      p ≠ q → 17*ε ≤ ‖p-q‖) :
      (∀ i, ‖mirror (centers S ε) i‖ = 1) ∧
      (∀ i j, i ≠ j → ε^5 ≤ ‖mirror (centers S ε) i - mirror (centers S ε) j‖) ∧
      (∀ i, ‖mirror (centers S ε) i - mirror (fun x : ↥S × Fin 4 => x.1.val) i‖ ≤ 8*ε^5) := by
  let T := S ∪ S.image (starRingEnd ℂ)
  have hgap (p q : ↥S) (hpq : p ≠ q) : 17*ε ≤ ‖p.val - q.val‖ :=
    hsep _ (Finset.mem_union_left _ p.property) _ (Finset.mem_union_left _ q.property)
      (fun h => hpq (Subtype.ext h))
  obtain ⟨hu, hpair, hoff⟩ := centers_at S hS he hsmall hgap
  have he5 : ε^5 ≤ ε := by
    simpa using pow_le_pow_of_le_one he.le (by linarith : ε ≤ 1) (show 1 ≤ (5:ℕ) by decide)
  let t (j : Fin 4) : ℝ := ((j.val:ℝ)+1)*ε^5
  have ht (j : Fin 4) : ε^5 ≤ t j := by
    exact le_mul_of_one_le_left (pow_pos he 5).le (by simp)
  have ht' (j : Fin 4) : t j ≤ 1 := by
    have hj : (j.val:ℝ) + 1 ≤ 4 := by exact_mod_cast j.isLt
    exact (mul_le_mul_of_nonneg_right hj (pow_pos he 5).le).trans (by linarith only [he5, hsmall])
  have hoff' (i : ↥S × Fin 4) : ‖conj (centers S ε i) - conj i.1.val‖ ≤ 8*ε^5 := by
    rw [← map_sub, Complex.norm_conj]
    exact hoff i
  have cross (i j : ↥S × Fin 4) : ε^5 ≤ ‖centers S ε i - conj (centers S ε j)‖ := by
    by_cases hs : i.1.val = conj j.1.val
    · rw [centers, centers, map_mul, ← hs, ← mul_sub, norm_mul, hS _ i.1.property, one_mul]
      exact reflected_chord (pow_pos he 5) (ht i.2) (ht' i.2) (ht j.2) (ht' j.2)
    · have hi : i.1.val ∈ T := Finset.mem_union_left _ i.1.property
      have hj : conj j.1.val ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.1.property)
      have hdist := hsep _ hi _ hj hs
      have h1 := norm_sub_le_norm_sub_add_norm_sub i.1.val (centers S ε i) (conj j.1.val)
      rw [norm_sub_rev i.1.val (centers S ε i)] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (centers S ε i) (conj (centers S ε j))
        (conj j.1.val)
      linarith only [hdist, h1, h2, hoff i, hoff' j, he5]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, _|_⟩ <;> simp [mirror, hu]
  · rintro ⟨i, _|_⟩ ⟨j, _|_⟩ hij
    · exact hpair i j (fun h => hij (Prod.ext h rfl))
    · exact cross i j
    · simpa [mirror, norm_sub_rev (conj (centers S ε i)) (centers S ε j)] using cross j i
    · simp only [mirror, ↓reduceIte, ← map_sub, Complex.norm_conj]
      exact hpair i j (fun h => hij (Prod.ext h rfl))
  · rintro ⟨i, _|_⟩
    · exact hoff i
    · exact hoff' i

theorem mirror_centers_spec (S : Finset ℂ) (hS : ∀ q ∈ S, ‖q‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ i, ‖mirror (centers S ε) i‖ = 1) ∧
      (∀ i j, i ≠ j → ε^5 ≤ ‖mirror (centers S ε) i - mirror (centers S ε) j‖) ∧
      (∀ i, ‖mirror (centers S ε) i - mirror (fun x : ↥S × Fin 4 => x.1.val) i‖ ≤ 8*ε^5) := by
  obtain ⟨D, hD, hgap⟩ := centers_gap (S ∪ S.image (starRingEnd ℂ))
  refine ⟨min (1/16) (D/17), lt_min (by norm_num) (by positivity), ?_⟩
  intro ε he hsmall
  obtain ⟨he16, heD⟩ := le_min_iff.mp hsmall
  refine mirror_centers_at S hS he he16 ?_
  intro p hp q hq hpq
  exact (show 17*ε ≤ D by linarith only [heD]).trans
    (hgap ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hpq (congrArg Subtype.val h)))

end
end Hinf
end

/-! ## The unconditional qualitative theorem -/

section
open Polynomial
namespace Hinf
noncomputable section

/-- The input predicate uses natural number multiplication throughout. -/
def ProductPartition {m : ℕ} (a : Fin m → ℕ) : Prop :=
  ∃ I : Finset (Fin m), (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i

theorem partition_cast {m : ℕ} (a : Fin m → ℕ) :
    ProductPartition a ↔ Split (fun i => (a i : ℝ)) := by
  unfold ProductPartition Split
  apply exists_congr
  intro I
  simp only [← Nat.cast_prod, Nat.cast_inj]

/-- A rational input in reduced form, identified with its function on the disk. -/
def Target (N : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ A B : ℂ[X], RatCoeffs A ∧ RatCoeffs B ∧
    A.natDegree ≤ N ∧ B.natDegree = N ∧ IsCoprime A B ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z / B.eval z = G z

/-- Centers, coefficients, and reflected terms of the approximation instance. -/
def candidate (S : Finset ℂ) (ε : ℝ) (d : ↥S × Fin 4 → ℂ) : ℂ → ℂ :=
  peakSum ε (mirror d) (mirror (centers S ε))

def Rounded {ι : Type} (u : ι → ℂ) (b : ι → ℝ) (ε : ℝ) (d : ι → ℂ) : Prop :=
  ∀ i, GaussianRat (d i) ∧ d i ≠ 0 ∧ ‖d i - (height ε (b i) : ℂ)*u i‖ ≤ (ε^2)^2

theorem rounding_exists {ι : Type} (u : ι → ℂ) (b : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d, Rounded u b ε d := by
  choose d hd using fun i => round_exists ((height ε (b i) : ℂ)*u i)
    (by positivity : 0 < (ε^2)^2)
  exact ⟨d, hd⟩

def dyadic (k : ℕ) : ℚ := (1/2 : ℚ)^k

def roundedWeights {m : ℕ} (a : Fin m → ℝ) (k : ℕ) (i : ↥(sampleSites m) × Fin 4) : ℂ :=
  gridRound k ((height (dyadic k) (sampleBound a i) : ℂ) * sampleDir a i)

/-- A fixed formula using only the integer input and the precision k.
No split or feasibility oracle is used to define this target. -/
def approximationTarget {m : ℕ} (a : Fin m → ℕ) (k : ℕ) : ℂ → ℂ :=
  candidate (sampleSites m) (dyadic k) (roundedWeights (fun i => (a i : ℝ)) k)

theorem weights_rounded {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    Rounded (sampleDir a) (sampleBound a) (dyadic k) (roundedWeights a k) :=
  fun _ => gridRound_spec k _

theorem target_of_separation {S : Finset ℂ} {m : ℕ} (hcard : S.card = 2*m+3)
    (hq : ∀ q ∈ S, GaussianRat q) {ε : ℚ} (he : 0 < (ε:ℝ)) (he1 : (ε:ℝ) < 1)
    {u : ↥S × Fin 4 → ℂ} {b : ↥S × Fin 4 → ℝ} {d : ↥S × Fin 4 → ℂ}
    (hd : Rounded u b ε d)
    (hw₁ : ∀ i, ‖mirror (centers S ε) i‖ = 1)
    (hw₂ : ∀ i j, i ≠ j → (ε:ℝ)^5 ≤ ‖mirror (centers S ε) i - mirror (centers S ε) j‖) :
    Target (16*m+24) (candidate S ε d) := by
  have hinj : Function.Injective (mirror (centers S ε)) := by
    intro i j h
    by_contra hij
    have bad := hw₂ i j hij
    rw [h, sub_self, norm_zero] at bad
    exact not_lt_of_ge bad (pow_pos he 5)
  have hne : ∀ i, mirror d i ≠ 0 := by
    rintro ⟨i, _ | _⟩
    · exact (hd i).2.1
    · exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hd i).2.1
  have hn : Fintype.card ((↥S × Fin 4) × Bool) = 16*m+24 := by
    simp [Fintype.card_prod, hcard]
    omega
  obtain ⟨hrp,hrq⟩ := rational_peaks hq (d := d) (fun i => (hd i).1) ε
  obtain ⟨hP,hQ,hcop,hstable,heval⟩ :=
    target_degree_spec _ _ he he1 hw₁ hinj hne
  exact ⟨_,_,hrp,hrq,hP.trans hn.le,hQ.trans hn,hcop,hstable,heval⟩

/-- Every choice of sufficiently precise weights works. The bound on the width
here is existential because it comes from compactness. -/
theorem uniform_construction {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) ≤ δ →
      ∀ d, Rounded (sampleDir (fun i => (a i : ℝ))) (sampleBound (fun i => (a i : ℝ))) ε d →
      Target (16*m+24) (candidate (sampleSites m) ε d) ∧
      (ProductPartition a ↔ Fits m (candidate (sampleSites m) ε d)) ∧
      (ProductPartition a ↔ StrictFit m ε (candidate (sampleSites m) ε d)) := by
  have ha' (i : Fin m) : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
  have hr (i : Fin m) : ∃ x : ℚ, (a i : ℝ) = (x : ℝ) := ⟨a i, by simp⟩
  obtain ⟨hcard,hS,hq,frame⟩ := canonical_frame ha'
  have hpos : 0 < (sampleSites m).card := by omega
  letI : Nonempty (↥(sampleSites m)) := (Finset.card_pos.mp hpos).to_subtype
  obtain ⟨δ₁,h₁,ht⟩ := frame_equivalence ha' hr frame
  obtain ⟨δ₂,h₂,hw⟩ := mirror_centers_spec _ hS
  refine ⟨min δ₁ (min δ₂ (1/2)),by positivity,?_⟩
  intro ε he hε d hd
  obtain ⟨he₁,hrest⟩ := le_min_iff.mp hε
  obtain ⟨he₂,hehalf⟩ := le_min_iff.mp hrest
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw ε he he₂
  obtain ⟨hfit,hstrict⟩ := ht ε he he₁ _ (mirror d) hw₁ hw₂ hw₃
    (mirror_round (u := sampleDir _) (b := sampleBound _) (ε := ε) (fun i => (hd i).2.2))
  exact ⟨target_of_separation hcard hq he (by linarith) hd hw₁ hw₂,
    (partition_cast a).trans hfit, (partition_cast a).trans hstrict⟩

/-- Main qualitative theorem. One sequence of explicitly specified rational
targets, with a fixed degree for all sufficiently large precisions. Both
directions hold at every precision beyond the instance-dependent cutoff. -/
theorem eventual_equivalence {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Target (16*m+24) (approximationTarget a k) ∧
      (ProductPartition a ↔ Fits m (approximationTarget a k)) ∧
      (ProductPartition a ↔ StrictFit m (dyadic k) (approximationTarget a k)) := by
  obtain ⟨δ,hδ,h⟩ := uniform_construction a ha
  obtain ⟨k₀,hk₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨k₀, fun k hk => h (dyadic k) (by unfold dyadic; positivity) ?_ _
    (weights_rounded _ k)⟩
  unfold dyadic
  push_cast
  exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num) hk).trans hk₀.le

end
end Hinf
end

/-! ## Clipping the projected coordinates -/

section
open scoped ComplexConjugate
namespace Hinf

/-- Project onto a scaled interval. If the scale vanishes an endpoint works. -/
private theorem clip_interval {a y lo hi t : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hlh : lo ≤ hi)
    (hl : lo * y ≤ a + t) (hh : a ≤ hi * y + t) :
    ∃ x : ℝ, lo ≤ x ∧ x ≤ hi ∧ |a - x*y| ≤ t := by
  by_cases left : a ≤ lo*y
  · exact ⟨lo, le_rfl, hlh, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  by_cases right : hi*y ≤ a
  · exact ⟨hi, hlh, le_rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hpos : 0 < y := by
    rcases hy.eq_or_lt with h|h
    · subst y
      simp only [mul_zero] at left right
      linarith
    · exact h
  refine ⟨a/y, (le_div_iff₀ hpos).mpr (not_le.mp left).le,
    (div_le_iff₀ hpos).mpr (not_le.mp right).le, ?_⟩
  rwa [div_mul_cancel₀ _ hpos.ne', sub_self, abs_zero]

/-- In the frame v*r the two coordinates of the error are each at most t in magnitude. -/
private theorem clip_compass {P Q r v : ℂ} {lo hi t : ℝ} (ht : 0 ≤ t) (hlh : lo ≤ hi)
    (hv : ‖v‖ = 1) (hr : ‖r‖ = 1) (hQ : Q = (‖Q‖ : ℂ) * r)
    (hc1 : lo * ‖Q‖ ≤ (conj (v*r) * P).re + t)
    (hc2 : -hi * ‖Q‖ ≤ (conj ((-v)*r) * P).re + t)
    (hc3 : 0 ≤ (conj ((Complex.I * v)*r) * P).re + t)
    (hc4 : 0 ≤ (conj ((-(Complex.I * v))*r) * P).re + t) :
    ∃ x : ℝ, lo ≤ x ∧ x ≤ hi ∧ ‖P - (x:ℂ)*v*Q‖ ≤ 2*t := by
  rw [neg_mul, neg_mul, map_neg, neg_mul, Complex.neg_re] at hc2
  rw [neg_mul, map_neg, neg_mul, Complex.neg_re] at hc4
  have him : |(conj (v*r) * P).im| ≤ t := by
    rw [mul_assoc Complex.I, map_mul, Complex.conj_I, neg_mul, neg_mul,
      Complex.neg_re, mul_assoc Complex.I, Complex.I_mul_re, neg_neg] at hc3 hc4
    rw [abs_le]
    constructor <;> linarith only [hc3, hc4]
  obtain ⟨x, hx, hx', hre⟩ := clip_interval ht (norm_nonneg _) hlh hc1 (by linarith only [hc2])
  refine ⟨x, hx, hx', ?_⟩
  have hunit : conj (v*r) * (v*r) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, hv, hr, one_mul,
      one_pow, Complex.ofReal_one]
  have hproj : conj (v*r) * ((x:ℂ)*v*Q) = (↑(x * ‖Q‖) : ℂ) := by
    calc
      _ = (↑(x * ‖Q‖) : ℂ) * (conj (v*r) * (v*r)) := by
        conv_lhs => rw [hQ]
        rw [Complex.ofReal_mul]
        ring
      _ = _ := by rw [hunit, mul_one]
  calc
    _ = ‖conj (v*r) * (P - (x:ℂ)*v*Q)‖ := by
      rw [norm_mul, Complex.norm_conj, norm_mul, hv, hr, one_mul, one_mul]
    _ ≤ 2*t := by
      rw [mul_sub, hproj]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, two_mul]
      exact add_le_add hre him

/-- One normalized coefficient pair works simultaneously for every covered segment. -/
theorem clipped {ι : Type} {m : ℕ} {p u : ι → ℂ} {b : ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : passes p u b m t) :
    ∃ f g : Fin (m+1) → ℂ, ‖(f,g)‖ = 1 ∧
      ∀ (q v : ℂ) (lo hi : ℝ), ‖v‖ = 1 → lo ≤ hi → Covers p u b q v lo hi →
        ∃ x : ℝ, lo ≤ x ∧ x ≤ hi ∧
          ‖(polyOf f).eval q - (x:ℂ)*v*(polyOf g).eval q‖ ≤ 2*t := by
  obtain ⟨f, g, hnorm, r, hr, hphase, htest⟩ := h
  refine ⟨f, g, hnorm, ?_⟩
  have single (q v : ℂ) (l : ℝ) (hc : ContainsTest p u b q v l) :
      (polyOf g).eval q = (‖(polyOf g).eval q‖ : ℂ) * r q ∧
      l * ‖(polyOf g).eval q‖ ≤ (conj (v*r q) * (polyOf f).eval q).re + t := by
    obtain ⟨i, rfl, rfl, rfl⟩ := hc
    exact ⟨hphase i, htest i⟩
  rintro q v lo hi hv hlh ⟨h1,h2,h3,h4⟩
  exact clip_compass ht hlh hv (hr q) (single _ _ _ h1).1 (single _ _ _ h1).2 (single _ _ _ h2).2
    (by simpa only [zero_mul] using (single _ _ _ h3).2)
    (by simpa only [zero_mul] using (single _ _ _ h4).2)

end Hinf
end

/-! ## Explicit bounds for the canonical family -/

section
namespace Hinf

/-- The modulus of the site product is at most the product of the input factors aᵢ + 1. -/
theorem siteProduct_le_weight {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {q : ℂ} (hq : ‖q‖ = 1) : ‖siteProduct a q‖ ≤ weight a := by
  rw [siteProduct, norm_prod, weight]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  apply (norm_sub_le _ _).trans
  rw [hq, Complex.norm_of_nonneg (shift_range (ha i)).1, add_comm]
  exact add_le_add_right ((shift_range (ha i)).2.le.trans (ha i)) _

private theorem sample_offset_le {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M) (hA : (weight a)^4 ≤ M) (hweight : 1 ≤ weight a)
    (hmass : weight a ≤ M) {q : ℂ} (hq : ‖q‖ = 1) (k : Fin 4) :
    |testBound a q k| ≤ M := by
  have hp := siteProduct_le_weight ha hq
  have hone : (1:ℝ) ≤ M := by linarith only [hM]
  have hlo : |siteLo a q| ≤ M := by
    unfold siteLo
    split
    · rwa [abs_one]
    · rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ hweight)).trans (hp.trans hmass)
  have hhi : |siteHi a q| ≤ M := by
    unfold siteHi
    split
    · rwa [abs_one]
    · rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      calc
        _ ≤ weight a * (weight a)^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
        _ = (weight a)^3 := by ring
        _ ≤ (weight a)^4 := pow_le_pow_right₀ hweight (by decide)
        _ ≤ M := hA
  change |if k = 0 then siteLo a q else if k = 1 then -siteHi a q else 0| ≤ M
  split_ifs
  · exact hlo
  · rwa [abs_neg]
  · rw [abs_zero]
    exact zero_le_one.trans hone

/-- A single bound controls the product, the variation, the number of tests,
the approximation order and every threshold of the canonical frame. -/
theorem canonical_bounds {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 1 ≤ a i)
    {M : ℝ} (hM : 100 ≤ M) (hA : (weight a)^4 ≤ M)
    (hn : ((16:ℝ)*m+25)^2 ≤ M) :
    Bounds a (fun i : (↥(sampleSites m) × Fin 4) × Bool => sampleBound a i.1) M := by
  obtain ⟨hcard, hsite, _⟩ := canonical_frame ha
  have hweight : 1 ≤ weight a := by
    unfold weight
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ))
      (g := fun i => a i + 1) (fun _ _ => zero_le_one)
      (fun i _ => show (1:ℝ) ≤ a i + 1 by linarith only [ha i])
    simpa using h
  have hmass : weight a ≤ M := by
    simpa using (pow_le_pow_right₀ hweight (show 1 ≤ 4 by decide)).trans hA
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  refine ⟨hM, hmass, ?_, ?_, ?_, ?_⟩
  · have hm2 : (m:ℝ)^2 ≤ M := by nlinarith only [hm, hn, sq_nonneg (m : ℝ)]
    have hA2 : (weight a)^2 ≤ M :=
      (pow_le_pow_right₀ hweight (show 2 ≤ 4 by decide)).trans hA
    nlinarith only [hm2, hA2, sq_nonneg (weight a - (m:ℝ))]
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, hcard,
      Fintype.card_fin, Fintype.card_bool]
    push_cast
    nlinarith only [hm, hn, sq_nonneg (m : ℝ)]
  · nlinarith only [hm, hn, sq_nonneg (m : ℝ)]
  · intro i
    exact sample_offset_le ha hM hA hweight hmass (hsite _ i.1.1.property) i.1.2

end Hinf
end

/-! ## Separation of the sample sites -/

section
open scoped ComplexConjugate
namespace Hinf

/-- Except for -1, every nominal site has an integer Cayley parameter.
Reflection negates that parameter. -/
private theorem sample_parameter {m : ℕ} {p : ℂ}
    (hp : p ∈ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ)) :
    p = -1 ∨ ∃ t : ℤ, |(t:ℝ)| ≤ 2*m+1 ∧ p = cayley t := by
  have hpos (z : ℂ) (hz : z ∈ sampleSites m) :
      z = -1 ∨ ∃ t : ℤ, |(t:ℝ)| ≤ 2*m+1 ∧ z = cayley t := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inr ⟨0, by simp; positivity, by simp [cayley]⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inl rfl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    refine Or.inr ⟨(i:ℤ) + 1, ?_, by simp⟩
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rcases Finset.mem_union.mp hp with hp | hp
  · exact hpos _ hp
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  rcases hpos z hz with rfl | ⟨t, ht, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨-t, by simpa using ht, by simp [cayley, sub_eq_add_neg]⟩

private theorem endpoint_chord (t : ℝ) :
    ‖cayley t - (-1)‖ * ‖1 - (t:ℂ)*Complex.I‖ = 2 := by
  have heq : (cayley t - (-1)) * (1 - (t:ℂ)*Complex.I) = 2 := by
    rw [cayley, sub_neg_eq_add, add_mul, div_mul_cancel₀ _ (cayley_den t)]
    ring
  rw [← norm_mul, heq]
  norm_num

/-- The norm of each Cayley denominator is bounded by 16m+25. Distinct
integer parameters differ by at least one, giving a uniform spacing bound. -/
theorem sample_spacing (m : ℕ) {M : ℝ} (hn : ((16:ℝ)*m+25)^2 ≤ M) :
    ∀ p ∈ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ),
    ∀ q ∈ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ),
    p ≠ q → 1/M ≤ ‖p-q‖ := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hn
  have hd (t : ℝ) (ht : |t| ≤ 2*m+1) : ‖1 - (t:ℂ)*Complex.I‖ ≤ 16*m+25 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith only [ht, Nat.cast_nonneg (α := ℝ) m]
  have hend (t : ℝ) (ht : |t| ≤ 2*m+1) : 1/M ≤ ‖cayley t - (-1)‖ := by
    have hdM : ‖1 - (t:ℂ)*Complex.I‖ ≤ M :=
      (hd _ ht).trans ((le_self_pow₀ (by linarith : (1:ℝ) ≤ 16*m+25)
        (by decide : (2:ℕ) ≠ 0)).trans hn)
    apply (div_le_iff₀ hM).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdM (norm_nonneg _))
    rw [endpoint_chord]
    norm_num
  intro p hp q hq hne
  rcases sample_parameter hp with rfl | ⟨t, ht, rfl⟩ <;>
    rcases sample_parameter hq with rfl | ⟨s, hs, rfl⟩
  · exact (hne rfl).elim
  · rw [norm_sub_rev]
    exact hend _ hs
  · exact hend _ ht
  · have hts : t ≠ s := fun h => hne (by rw [h])
    have hint : (1:ℤ) ≤ |t - s| := by
      exact Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hts))
    have hr : (1:ℝ) ≤ |(t:ℝ) - s| := by exact_mod_cast hint
    have hdM := (mul_le_mul (hd _ ht) (hd _ hs) (norm_nonneg _) (by positivity)).trans
      (show (16*(m:ℝ)+25)*(16*m+25) ≤ M by rw [← sq]; exact hn)
    apply (div_le_iff₀ hM).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdM (norm_nonneg _))
    rw [cayley_chord]
    linarith only [hr]

end Hinf
end

/-! ## The finite test that remains at prescribed precision -/

section
open Polynomial
namespace Hinf
noncomputable section

/-- Approximate segment constraints on a normalized polynomial pair. -/
def FiniteTests {m : ℕ} (a : Fin m → ℕ) (η : ℝ) : Prop :=
  ∃ f g : Fin (m+1) → ℂ, ‖(f,g)‖ = 1 ∧
    ∀ q ∈ sampleSites m ∪ (sampleSites m).image (starRingEnd ℂ),
      ∃ v : ℂ, siteSet (fun i => (a i : ℝ)) q v ∧
        ‖(polyOf f).eval q - v * (polyOf g).eval q‖ ≤ η

/-- The remaining quantitative implication. Its proof is outside this file. -/
def FiniteGap {m : ℕ} (a : Fin m → ℕ) (η : ℝ) : Prop :=
  FiniteTests a η → ProductPartition a

/-- Clip the two projected coordinates to recover the finite tests. -/
theorem tests_of_passes {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i)
    {t η : ℝ} (ht : 0 ≤ t) (hle : 2*t ≤ η)
    (h : passes (mirror (fun x : ↥(sampleSites m) × Fin 4 => x.1.val))
      (mirror (sampleDir (fun i => (a i : ℝ)))) (fun i => sampleBound (fun j =>
        (a j : ℝ)) i.1) m t) : FiniteTests a η := by
  have ha' (i : Fin m) : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
  obtain ⟨f,g,hfg,hclip⟩ := clipped ht h
  refine ⟨f,g,hfg,?_⟩
  intro q hq
  obtain ⟨v,l,r,hv,hlr,hcov,hsite⟩ := canonical_covers ha' q hq
  obtain ⟨x,hx,hx',he⟩ := hclip q v l r hv hlr hcov
  exact ⟨_,hsite x hx hx',he.trans hle⟩

private theorem width_bounds {M ε : ℝ} (hM : 100 ≤ M) (he : 0 < ε) (hs : ε*M^3 ≤ 1) :
    ε ≤ 1/16 ∧ 17*ε ≤ 1/M := by
  have hp : 0 < M := by linarith
  have h₂ : 100*M ≤ M^2 := by nlinarith
  have h₃ : 100*M^2 ≤ M^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg M)]
  have h : 17*ε*M ≤ 1 := by
    have hx := mul_le_mul_of_nonneg_left (by linarith : 17*M ≤ M^3) he.le
    linarith only [hs, hx]
  exact ⟨by nlinarith only [h, he, mul_le_mul_of_nonneg_right hM he.le],
    (le_div_iff₀ hp).mpr h⟩

/-- At a prescribed precision the forward direction and the extraction of
finite tests are unconditional. No compactness argument enters this theorem. -/
theorem prescribed_tests {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) (k : ℕ)
    {M η : ℝ} (hM : 100 ≤ M) (hA : (weight (fun i => (a i : ℝ)))^4 ≤ M)
    (hn : ((16:ℝ)*m+25)^2 ≤ M) (hs : (dyadic k : ℝ)*M^3 ≤ 1)
    (ht : 128*M*(dyadic k : ℝ) ≤ η) :
    Target (16*m+24) (approximationTarget a k) ∧
    (Fits m (approximationTarget a k) → FiniteTests a η) ∧
    (ProductPartition a → StrictFit m (dyadic k) (approximationTarget a k)) := by
  have ha' (i : Fin m) : 1 ≤ (a i : ℝ) := by exact_mod_cast ha i
  have hr (i : Fin m) : ∃ x : ℚ, (a i : ℝ) = (x : ℝ) := ⟨a i, by simp⟩
  obtain ⟨hcard,hS,hq,frame⟩ := canonical_frame ha'
  have hpos : 0 < (sampleSites m).card := by omega
  letI : Nonempty (↥(sampleSites m)) := (Finset.card_pos.mp hpos).to_subtype
  have hp : 0 < M := by linarith
  have he : 0 < (dyadic k : ℝ) := by unfold dyadic; positivity
  obtain ⟨hwidth,hsep⟩ := width_bounds hM he hs
  obtain ⟨h₁,h₂,h₃⟩ := mirror_centers_at _ hS he hwidth
    (fun x hx y hy hne => hsep.trans (sample_spacing m hn x hx y hy hne))
  have hround := weights_rounded (fun i => (a i : ℝ)) k
  have hb := canonical_bounds ha' hM hA hn
  have hm := mirror_round (u := sampleDir _) (b := sampleBound _) (ε := dyadic k)
      (fun i => (hround i).2.2)
  refine ⟨target_of_separation hcard hq he (by linarith) hround h₁ h₂, ?_, ?_⟩
  · rintro ⟨P,Q,hP,hQ,hden,hfit⟩
    refine tests_of_passes ha (by positivity : 0 ≤ 64*M*(dyadic k : ℝ))
      (by linarith only [ht]) ?_
    exact fit_tests _ _ _ _ _ hM he hs hb.count frame.site h₁ h₂ h₃ frame.unit
      hb.offsets hm hb.order hP hQ hden hfit
  · intro h
    have hsplit := (partition_cast a).mp h
    obtain ⟨I,hI⟩ := hsplit
    obtain ⟨P,Q,hpr,hqr,hP,hQ,hcop,hden,heval⟩ := model_rat_degree ha' hr I
      (↑((dyadic k:ℝ)^2) : ℂ) (by exact_mod_cast (pow_pos he 2).ne')
      ⟨(dyadic k)^2, by push_cast; rfl⟩
    refine ⟨P,Q,hpr,hqr,hP,hQ,hcop,hden,?_⟩
    intro z hz
    rw [heval z hz.le]
    exact forward_error _ ha' I hI _ _ _ _ _ hM he hs hb.mass hb.variation hb.count
      frame.site h₁ h₂ h₃ frame.unit hb.offsets hm frame.valid z hz

theorem precision_bounds {m : ℕ} (hm : 1 ≤ m) {M ε : ℝ} (hM : 100 ≤ M)
    (he : ε = 1 / M^(100*m)) :
    ε*M^3 ≤ 1 ∧ 128*M*ε ≤ 1 / M^(40*m) := by
  have h1 : 1 ≤ M := by linarith
  have hp : 0 < M := by linarith
  rw [he, div_mul_eq_mul_div, one_mul, mul_one_div]
  constructor
  · exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ h1 (by omega))
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h : 128*M ≤ M^3 := by
      have h₂ : 128 ≤ M^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right h₂ hp.le]
    calc
      _ ≤ M^3 * M^(40*m) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by omega)

end
end Hinf
end

/-! ## Input length and the polynomial precision bound -/

section
namespace Hinf

/-- Binary digits of the inputs, one separator per entry, and two delimiters. -/
def inputLength {m : ℕ} (a : Fin m → ℕ) : ℕ := 2 + m + ∑ i, (a i).size

/-- A common bound for the canonical tests, expressed in terms of the binary input length. -/
noncomputable def scale {m : ℕ} (a : Fin m → ℕ) : ℝ := (2:ℝ)^(12*(inputLength a)^3)

/-- The dyadic precision used for the target. -/
def precision {m : ℕ} (a : Fin m → ℕ) : ℕ := (12*(inputLength a)^3)*(100*m)

/-- The number of precision bits grows at most quartically in the input length. -/
theorem precision_le {m : ℕ} (a : Fin m → ℕ) : precision a ≤ 1200 * inputLength a ^ 4 := by
  have hm : m ≤ inputLength a := by unfold inputLength; omega
  calc
    precision a ≤ (12 * inputLength a ^ 3) * (100 * inputLength a) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = 1200 * inputLength a ^ 4 := by ring

theorem scale_bounds {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    100 ≤ scale a ∧ (weight (fun i => (a i : ℝ)))^4 ≤ scale a ∧
    ((16:ℝ)*m+25)^2 ≤ scale a ∧ (dyadic (precision a) : ℝ) = 1 / (scale a)^(100*m) := by
  have hl : 2 + m + ∑ i, (a i).size ≤ (inputLength a)^3 :=
    Nat.le_self_pow (by decide : 3 ≠ (0:ℕ)) (inputLength a)
  have htwo : 1 ≤ (2:ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans (b := (2:ℝ)^7) (by norm_num)
    exact pow_le_pow_right₀ htwo (by omega)
  · have hn (i : Fin m) : 0 ≤ (a i:ℝ) + 1 := by
      have hi : 1 ≤ (a i:ℝ) := by exact_mod_cast ha i
      linarith only [hi]
    have hbit (i : Fin m) : (a i:ℝ) + 1 ≤ 2 ^ (a i).size := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_size_self (a i))
    unfold weight
    calc
      _ ≤ (∏ i, (2:ℝ) ^ (a i).size)^4 :=
        pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hn i))
          (Finset.prod_le_prod (fun i _ => hn i) (fun i _ => hbit i)) _
      _ = (2:ℝ)^((∑ i, (a i).size)*4) := by rw [Finset.prod_pow_eq_pow_sum, pow_mul]
      _ ≤ scale a := pow_le_pow_right₀ htwo (by omega)
  · have hm : (m : ℝ) + 1 ≤ (2:ℝ)^m := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
    have hcard : (16:ℝ)*m + 25 ≤ (2:ℝ)^(5 + m) := by
      rw [pow_add]
      linarith only [hm, Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ ((2:ℝ)^(5 + m))^2 := pow_le_pow_left₀ (by positivity) hcard _
      _ = (2:ℝ)^((5 + m)*2) := (pow_mul _ _ _).symm
      _ ≤ scale a := pow_le_pow_right₀ htwo (by omega)
  · rw [dyadic, precision, scale, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, div_pow, one_pow, pow_mul]

end Hinf
end

/-! ## The two results at polynomial precision -/

section
namespace Hinf
noncomputable section

/-- The very small residual needed in the finite-site statement. -/
def tolerance {m : ℕ} (a : Fin m → ℕ) : ℝ := 1 / (scale a)^(40*m)

/-- What Lean proves for the explicit polynomial number of precision bits.
In particular, no quantitative gap is assumed to obtain the target, the
forward implication, or the normalized finite tests from an arbitrary fit. -/
theorem polynomial_precision_tests {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    precision a ≤ 1200 * (inputLength a)^4 ∧
    Target (16*m+24) (approximationTarget a (precision a)) ∧
    (Fits m (approximationTarget a (precision a)) → FiniteTests a (tolerance a)) ∧
    (ProductPartition a →
      StrictFit m (dyadic (precision a)) (approximationTarget a (precision a))) := by
  obtain ⟨hM,hA,hn,he⟩ := scale_bounds a ha
  obtain ⟨hs, ht⟩ := precision_bounds hm hM he
  exact ⟨precision_le a, prescribed_tests a ha _ hM hA hn hs ht⟩

/-- Conditional result at the stated polynomial precision.
The hypothesis gap is the quantitative finite-site lemma. It is not introduced
as an axiom. No complexity-class or execution-time assertion is made here. -/
theorem polynomial_precision_equivalence {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (gap : FiniteGap a (tolerance a)) :
    Target (16*m+24) (approximationTarget a (precision a)) ∧
    (ProductPartition a ↔ Fits m (approximationTarget a (precision a))) ∧
    (ProductPartition a ↔
      StrictFit m (dyadic (precision a)) (approximationTarget a (precision a))) := by
  obtain ⟨_,target,toTests,ofSplit⟩ := polynomial_precision_tests hm a ha
  have he : 0 < (dyadic (precision a) : ℝ) := by unfold dyadic; positivity
  exact ⟨target, ⟨fun h => strict_fits he (ofSplit h), fun h => gap (toTests h)⟩,
    ⟨ofSplit, fun h => gap (toTests (strict_fits he h))⟩⟩

end
end Hinf
end
