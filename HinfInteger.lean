import HinfQuantitative
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Surd -/
section


namespace Hinf

/-- A coordinate specified by four bounded integers and one positive square root. -/
def SurdBound (bits : ℕ) (x : ℝ) : Prop :=
  ∃ (A B : ℤ) (C D : ℕ), 0 < C ∧ 0 < D ∧
    |(A:ℝ)| ≤ 2^bits ∧ |(B:ℝ)| ≤ 2^bits ∧ (C:ℝ) ≤ 2^bits ∧ (D:ℝ) ≤ 2^bits ∧
    x = ((A:ℝ) + (B:ℝ)/Real.sqrt C)/(D:ℝ)

end Hinf

end

/-! ## Floor -/
section






namespace Hinf

/-- Taking the floor before dividing by a positive integer does not alter
the final floor, including when the input is negative. -/
private theorem real_floor_ediv (x : ℝ) (C : ℕ) (hC : 0 < C) :
    ⌊x⌋ / (C : ℤ) = ⌊x / (C:ℝ)⌋ := by
  apply eq_of_forall_le_iff
  intro i
  rw [Int.le_ediv_iff_mul_le (by exact_mod_cast hC : (0:ℤ) < C),
    Int.le_floor, Int.le_floor, le_div_iff₀ (by exact_mod_cast hC : (0:ℝ) < C),
    Int.cast_mul, Int.cast_natCast]

private theorem floor_neg_sqrt (B : ℕ) :
    ⌊-Real.sqrt (B : ℝ)⌋ =
      -(B.sqrt : ℤ) - (if B.sqrt^2 = B then 0 else 1) := by
  have hl : (B.sqrt:ℝ) ≤ Real.sqrt (B : ℝ) := by
    have h := Int.floor_le (Real.sqrt (B:ℝ))
    rwa [Real.floor_real_sqrt_eq_nat_sqrt, Int.cast_natCast] at h
  have hu : Real.sqrt (B:ℝ) < (B.sqrt:ℝ)+1 := by
    have h := Int.lt_floor_add_one (Real.sqrt (B:ℝ))
    rwa [Real.floor_real_sqrt_eq_nat_sqrt, Int.cast_natCast] at h
  by_cases h : B.sqrt^2 = B
  · have he : Real.sqrt (B:ℝ) = (B.sqrt:ℝ) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      exact_mod_cast h.symm
    rw [he, if_pos h, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have he : Real.sqrt (B:ℝ) ≠ (B.sqrt:ℝ) := by
      intro hh
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)] at hh
      exact h (by exact_mod_cast hh.symm)
    have hl' := lt_of_le_of_ne hl (Ne.symm he)
    rw [if_neg h, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

/-- Integer division and integer square root compute the required signed
floor, using a one-unit correction for negative nonsquare terms. -/
def signedSqrtFloor (A : ℤ) (B C : ℕ) (neg : Bool) : ℤ :=
  (A + (if neg then -(B.sqrt:ℤ) - (if B.sqrt^2 = B then 0 else 1)
    else (B.sqrt:ℤ))) / (C:ℤ)

theorem signedSqrtFloor_eq (A : ℤ) (B C : ℕ) (neg : Bool) (hC : 0 < C) :
    signedSqrtFloor A B C neg =
      ⌊((A : ℝ) + (if neg then -Real.sqrt B else Real.sqrt B)) / (C : ℝ)⌋ := by
  rw [← real_floor_ediv _ _ hC, Int.floor_intCast_add, signedSqrtFloor]
  cases neg <;> simp only [Bool.false_eq_true, if_false, if_true,
    Real.floor_real_sqrt_eq_nat_sqrt, floor_neg_sqrt]

/-- Integer inputs for the dyadic-grid rounding primitive. -/
def surdFloor (A B : ℤ) (C D : ℕ) : ℤ :=
  signedSqrtFloor (A*C) (B.natAbs^2*C) (D*C) (decide (B < 0))

theorem surdFloor_eq (A B : ℤ) (C D : ℕ) (hC : 0 < C) (hD : 0 < D) :
    surdFloor A B C D = ⌊((A:ℝ) + (B:ℝ)/Real.sqrt C)/(D:ℝ)⌋ := by
  have hc : 0 < (C:ℝ) := by exact_mod_cast hC
  have hs : 0 < Real.sqrt (C:ℝ) := Real.sqrt_pos.mpr hc
  have hb : (B.natAbs : ℝ) = |(B:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hroot : Real.sqrt ((B.natAbs^2*C:ℕ):ℝ) = |(B:ℝ)| * Real.sqrt C := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), hb]
  have hsgn :
      (if decide (B < 0) then -Real.sqrt ((B.natAbs^2*C:ℕ):ℝ)
        else Real.sqrt ((B.natAbs^2*C:ℕ):ℝ)) = (B:ℝ)*Real.sqrt C := by
    rw [hroot]
    by_cases h : B < 0
    · simp only [decide_eq_true_eq, if_pos h, abs_of_neg (by exact_mod_cast h : (B:ℝ)<0),
        neg_mul, neg_neg]
    · simp only [decide_eq_true_eq, if_neg h,
        abs_of_nonneg (by exact_mod_cast le_of_not_gt h : 0 ≤ (B:ℝ))]
  rw [surdFloor, signedSqrtFloor_eq _ _ _ _ (Nat.mul_pos hD hC), hsgn,
    Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  congr 1
  have he : (B:ℝ) * Real.sqrt (C:ℝ) = B / Real.sqrt (C:ℝ) * C := by
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne', mul_assoc, Real.mul_self_sqrt hc.le]
  rw [he, ← add_mul, mul_div_mul_right _ _ hc.ne']

/-- Compute the exact floor of a rational number plus a rational multiple
of a reciprocal square root. No real arithmetic appears in this function. -/
def rationalSurdFloor (x y z : ℚ) : ℤ :=
  surdFloor (x.num * y.den) (y.num * x.den * z.den)
    (z.num.natAbs * z.den) (x.den * y.den)

theorem rationalSurdFloor_eq (x y z : ℚ) (hz : 0 < z) :
    rationalSurdFloor x y z = ⌊(x:ℝ) + (y:ℝ) / Real.sqrt (z:ℝ)⌋ := by
  have hn : 0 < z.num := Rat.num_pos.mpr hz
  have hn' : 0 < z.num.natAbs := Int.natAbs_pos.mpr hn.ne'
  have hzn : 0 < (z.num:ℝ) := by exact_mod_cast hn
  have hzd : 0 < (z.den:ℝ) := by exact_mod_cast z.den_pos
  have hxd : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  have hyd : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
  have hzr : 0 < (z:ℝ) := by exact_mod_cast hz
  have hs : 0 < Real.sqrt (z:ℝ) := Real.sqrt_pos.mpr hzr
  have hr : Real.sqrt ((z.num.natAbs * z.den : ℕ) : ℝ) =
      Real.sqrt (z:ℝ) * z.den := by
    rw [Nat.cast_mul, ← Int.cast_natCast z.num.natAbs, Int.natAbs_of_nonneg hn.le,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt hzr.le, Rat.cast_def z]
    field_simp
  rw [rationalSurdFloor, surdFloor_eq _ _ _ _ (Nat.mul_pos hn' z.den_pos)
    (Nat.mul_pos x.den_pos y.den_pos), hr, Rat.cast_def x, Rat.cast_def y]
  push_cast
  congr 1
  field_simp

end Hinf

end

/-! ## FloorBound -/
section



namespace Hinf

/-- The numerator has absolute value bounded by the sum of the two input
magnitudes and a possible one-unit correction. Division only reduces it. -/
private theorem signed_floor_size (A : ℤ) (B C : ℕ) (neg : Bool) :
    (signedSqrtFloor A B C neg).natAbs ≤ A.natAbs + (B + 1) := by
  unfold signedSqrtFloor
  refine (Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  split
  · apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.sqrt_le_self B) (by split <;> decide)
  · rw [Int.natAbs_natCast]
    exact (Nat.sqrt_le_self B).trans (Nat.le_succ _)

/-- Fixed-size inputs guarantee a bound on the integer square-root operand,
the product in the numerator, the denominator and the final integer output. -/
theorem surdFloor_size {bits : ℕ} {A B : ℤ} {C D : ℕ}
    (ha : A.natAbs ≤ 2^bits) (hb : B.natAbs ≤ 2^bits)
    (hc : C ≤ 2^bits) (hd : D ≤ 2^bits) :
    (A*(C:ℤ)).natAbs ≤ 2^(2*bits) ∧ B.natAbs^2*C ≤ 2^(3*bits) ∧
    D*C ≤ 2^(2*bits) ∧ (surdFloor A B C D).natAbs ≤ 2^(3*bits+2) := by
  have ha' : (A*(C:ℤ)).natAbs ≤ 2^(2*bits) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, two_mul, pow_add]
    exact Nat.mul_le_mul ha hc
  have hb' : B.natAbs^2*C ≤ 2^(3*bits) := by
    rw [show 3*bits = bits*2 + bits by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb _) hc
  refine ⟨ha',hb',?_,?_⟩
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul hd hc
  · apply (signed_floor_size _ _ _ _).trans
    have ha'' := ha'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*bits ≤ 3*bits by omega))
    have hn : 0 < (2:ℕ)^(3*bits) := by positivity
    rw [pow_add]
    omega

theorem surdBound_floor {bits : ℕ} {x : ℝ} (h : SurdBound bits x) :
    ∃ (A B : ℤ) (C D : ℕ), A.natAbs ≤ 2^bits ∧ B.natAbs ≤ 2^bits ∧
      0 < C ∧ C ≤ 2^bits ∧ 0 < D ∧ D ≤ 2^bits ∧
      surdFloor A B C D = ⌊x⌋ ∧
      (A*(C:ℤ)).natAbs ≤ 2^(2*bits) ∧ B.natAbs^2*C ≤ 2^(3*bits) ∧
      D*C ≤ 2^(2*bits) ∧ ⌊x⌋.natAbs ≤ 2^(3*bits+2) := by
  obtain ⟨A,B,C,D,hc,hd,hA,hB,hC,hD,rfl⟩ := h
  have aux (n : ℤ) (hn : |(n:ℝ)| ≤ 2^bits) : n.natAbs ≤ 2^bits := by
    have hh : (n.natAbs:ℝ) ≤ 2^bits := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hn
    exact_mod_cast hh
  have hc' : C ≤ 2^bits := by exact_mod_cast hC
  have hd' : D ≤ 2^bits := by exact_mod_cast hD
  refine ⟨A,B,C,D, aux _ hA,aux _ hB,hc,hc',hd,hd',surdFloor_eq A B C D hc hd,?_⟩
  rw [← surdFloor_eq A B C D hc hd]
  exact surdFloor_size (aux _ hA) (aux _ hB) hc' hd'

/-- Multiplication by a power of two increases the integer input bounds
by the exponent. The same square-root radicand can be retained. -/
theorem surdBound_scale {bits : ℕ} {x : ℝ} (h : SurdBound bits x) (k : ℕ) :
    SurdBound (k+bits) ((2:ℝ)^k * x) := by
  obtain ⟨A,B,C,D,hc,hd,hA,hB,hC,hD,rfl⟩ := h
  refine ⟨(2:ℤ)^k*A,(2:ℤ)^k*B,C,D,hc,hd,?_,?_,?_,?_,?_⟩
  · push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k), pow_add]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  · push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k), pow_add]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · exact hC.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact hD.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · push_cast
    rw [← mul_div_assoc, mul_add, ← mul_div_assoc]


/-- Each recursive call fixes one bit by an integer comparison. -/
def bisectSqrt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, l => l
  | k+1, l =>
    let u := l + 2^k
    bisectSqrt n k (if u^2 ≤ n then u else l)

theorem bisectSqrt_eq (n k l : ℕ) (hl : l ≤ n.sqrt) (hu : n.sqrt < l + 2^k) :
    bisectSqrt n k l = n.sqrt := by
  induction k generalizing l with
  | zero =>
    rw [pow_zero] at hu
    rw [bisectSqrt]
    omega
  | succ k ih =>
    rw [pow_succ] at hu
    rw [bisectSqrt]
    split
    · rename_i h
      apply ih _ (Nat.le_sqrt'.mpr h)
      omega
    · rename_i h
      exact ih _ hl (Nat.sqrt_lt'.mpr (lt_of_not_ge h))

/-- A version with exactly 3b+1 bisection steps for b-bit input parameters. -/
def boundedSurdFloor (bits : ℕ) (A B : ℤ) (C D : ℕ) : ℤ :=
  let R := B.natAbs^2*C
  let v := bisectSqrt R (3*bits+1) 0
  let addend := if B < 0 then -(v:ℤ) - (if v^2 = R then 0 else 1) else (v:ℤ)
  (A*C + addend) / ((D*C:ℕ):ℤ)

theorem boundedSurdFloor_eq {bits : ℕ} (A B : ℤ) (C D : ℕ)
    (hb : B.natAbs ≤ 2^bits) (hc : C ≤ 2^bits) :
    boundedSurdFloor bits A B C D = surdFloor A B C D := by
  have hh : B.natAbs^2*C ≤ 2^(3*bits) := by
    rw [show 3*bits = bits*2 + bits by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb _) hc
  have h : (B.natAbs^2*C).sqrt < 0 + 2^(3*bits+1) := by
    have hp : 0 < (2:ℕ)^(3*bits) := by positivity
    have hm := (Nat.sqrt_le_self _).trans hh
    rw [pow_succ (2 : ℕ) (3*bits)]
    omega
  simp only [boundedSurdFloor, bisectSqrt_eq _ _ _ (Nat.zero_le _) h,
    surdFloor, signedSqrtFloor, decide_eq_true_eq]

/-- An exact scaled grid coordinate from bounded-size integers. -/
theorem scaled_surd_floor {bits : ℕ} {x : ℝ} (h : SurdBound bits x) (k : ℕ) :
    ∃ (A B : ℤ) (C D : ℕ), A.natAbs ≤ 2^(k+bits) ∧ B.natAbs ≤ 2^(k+bits) ∧
      0 < C ∧ C ≤ 2^(k+bits) ∧ 0 < D ∧ D ≤ 2^(k+bits) ∧
      boundedSurdFloor (k+bits) A B C D = ⌊(2:ℝ)^k * x⌋ ∧
      ⌊(2:ℝ)^k * x⌋.natAbs ≤ 2^(3*(k+bits)+2) := by
  obtain ⟨A,B,C,D,ha,hb,hc,hc',hd,hd',he,_,_,_,hsize⟩ :=
    surdBound_floor (surdBound_scale h k)
  exact ⟨A,B,C,D,ha,hb,hc,hc',hd,hd',(boundedSurdFloor_eq _ _ _ _ hb hc').trans he,hsize⟩

/-- A computation certificate for square-root bisection. The indices
track the number of comparisons, initial lower bound, and final answer.
Each comparison uses a trial square strictly below `limit`. -/
inductive SqrtTrace (n limit : ℕ) : ℕ → ℕ → ℕ → Prop
  | done (l : ℕ) : SqrtTrace n limit 0 l l
  | step {k l result : ℕ} (hsize : (l + 2^k)^2 < limit)
      (tail : SqrtTrace n limit k (if (l + 2^k)^2 ≤ n then l + 2^k else l) result) :
      SqrtTrace n limit (k+1) l result

theorem bisectSqrt_trace (n bits k l : ℕ) (h : l + 2^k ≤ 2^bits) :
    SqrtTrace n (2^(2*bits)) k l (bisectSqrt n k l) := by
  induction k generalizing l with
  | zero => exact SqrtTrace.done l
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ] at h
    rw [bisectSqrt]
    apply SqrtTrace.step
    · rw [two_mul, pow_add, sq]
      exact Nat.mul_self_lt_mul_self (by omega)
    · apply ih
      split <;> omega

/-- For b-bit inputs, the bisection inside `boundedSurdFloor` returns
the exact integer square root after 3b+1 comparisons. Every trial
square has at most 6b+2 binary digits. -/
theorem boundedSurdFloor_trace {bits : ℕ} {B : ℤ} {C : ℕ}
    (hb : B.natAbs ≤ 2^bits) (hc : C ≤ 2^bits) :
    SqrtTrace (B.natAbs^2*C) (2^(6*bits+2)) (3*bits+1) 0 (B.natAbs^2*C).sqrt := by
  have hm : B.natAbs^2*C ≤ 2^(3*bits) :=
    (surdFloor_size (A := B) (D := C) hb hb hc hc).2.1
  have hu : (B.natAbs^2*C).sqrt < 0 + 2^(3*bits+1) := by
    have hp : 0 < (2:ℕ)^(3*bits) := by positivity
    have hr := (Nat.sqrt_le_self _).trans hm
    rw [pow_succ (2 : ℕ) (3*bits)]
    omega
  have ht := bisectSqrt_trace (B.natAbs^2*C) (3*bits+1) (3*bits+1) 0 (by simp)
  rwa [bisectSqrt_eq _ _ _ (Nat.zero_le _) hu, show 2*(3*bits+1) = 6*bits+2 by omega] at ht

end Hinf

end

/-! ## IntegerCost -/
section



namespace Hinf

/-- Integer registers for one point. The complex sample is the pair of signed
numerators divided by the positive common denominator. The counter records
integer arithmetic operations, with repeated expressions charged each time. -/
structure SampleState where
  weightNum : ℤ
  denNum : ℤ
  realNum : ℤ
  imagNum : ℤ
  ops : ℕ
deriving Repr

private structure SampleOp where
  value : ℤ
  count : ℕ

private def reg (z : ℤ) : SampleOp := ⟨z,0⟩
private def opAdd (x y : SampleOp) : SampleOp := ⟨x.value+y.value, x.count+y.count+1⟩
private def opSub (x y : SampleOp) : SampleOp := ⟨x.value-y.value, x.count+y.count+1⟩
private def opMul (x y : SampleOp) : SampleOp := ⟨x.value*y.value, x.count+y.count+1⟩

/-- The next numerator factor is 2(1 − at²) + 2it(a+1).
This is (a+1)(1−t²+2it) − (a−1)(1+t²), after cancellation. -/
def sampleStep (t a : ℕ) (s : SampleState) : SampleState :=
  let b := opAdd (reg a) (reg 1)
  let sq := opMul (reg t) (reg t)
  let x := opMul (reg 2) (opSub (reg 1) (opMul (reg a) sq))
  let y := opMul (opMul (reg 2) (reg t)) b
  let h := opMul (reg s.weightNum) b
  let d := opMul (opMul (reg s.denNum) b) (opAdd (reg 1) sq)
  let r := opSub (opMul x (reg s.realNum)) (opMul y (reg s.imagNum))
  let i := opAdd (opMul y (reg s.realNum)) (opMul x (reg s.imagNum))
  ⟨h.value,d.value,r.value,i.value,s.ops + (h.count+d.count+r.count+i.count)⟩

/-- A reverse traversal of the input, using only integer arithmetic. -/
def sampleLoop (t : ℕ) : List ℕ → SampleState
  | [] => ⟨1,1,1,0,0⟩
  | a :: xs => sampleStep t a (sampleLoop t xs)

def sampleData {m : ℕ} (a : Fin m → ℕ) (t : ℕ) : SampleState := sampleLoop t (List.ofFn a)

theorem sampleLoop_ops (t : ℕ) (xs : List ℕ) :
    (sampleLoop t xs).ops = 27*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (sampleLoop t xs).ops + 27 = 27 * (xs.length + 1)
    rw [ih, mul_add, mul_one]

private noncomputable def registerValue (s : SampleState) : ℂ :=
  (s.realNum:ℂ) + (s.imagNum:ℂ)*Complex.I

private theorem integer_cayley (t : ℕ) :
    (1 + (t:ℂ)^2) * cayley (t:ℝ) = 1 - (t:ℂ)^2 + 2*(t:ℂ)*Complex.I := by
  rw [cayley, ← mul_div_assoc, div_eq_iff (cayley_den _)]
  push_cast
  apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring

private theorem integer_factor (t a : ℕ) :
    2*(1-(a:ℂ)*((t:ℂ)*(t:ℂ))) + 2*(t:ℂ)*((a:ℂ)+1)*Complex.I =
    ((a:ℂ)+1)*(1+(t:ℂ)^2)*(cayley (t:ℝ) - (shift (a:ℝ):ℂ)) := by
  have hs : ((a:ℂ)+1) * (shift (a:ℝ):ℂ) = (a:ℂ)-1 := by
    have h : ((a:ℝ)+1) * shift (a:ℝ) = (a:ℝ)-1 :=
      mul_div_cancel₀ ((a:ℝ)-1) (by positivity : (a:ℝ)+1 ≠ 0)
    simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_natCast] using congrArg Complex.ofReal h
  rw [mul_sub (((a:ℂ)+1)*(1+(t:ℂ)^2)), mul_assoc _ _ (cayley _), integer_cayley,
    mul_right_comm _ _ (shift (a:ℝ):ℂ), hs]
  ring

private theorem step_value (t a : ℕ) (s : SampleState) :
    registerValue (sampleStep t a s) =
    ((a:ℂ)+1)*(1+(t:ℂ)^2)*(cayley (t:ℝ) - (shift (a:ℝ):ℂ)) * registerValue s := by
  rw [← integer_factor]
  simp only [registerValue, sampleStep, opAdd, opMul, opSub, reg]
  push_cast
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem sampleLoop_spec (t : ℕ) (xs : List ℕ) :
    let s := sampleLoop t xs
    (s.weightNum : ℝ) = (xs.map (fun a : ℕ => (a:ℝ)+1)).prod ∧
    (s.denNum : ℝ) = (s.weightNum:ℝ) * (1+(t:ℝ)^2)^xs.length ∧
    registerValue s = (s.denNum:ℂ) *
      (xs.map (fun a : ℕ => cayley (t:ℝ) - (shift (a:ℝ):ℂ))).prod := by
  induction xs with
  | nil => simp [sampleLoop,registerValue]
  | cons a xs ih =>
    dsimp only at ih ⊢
    obtain ⟨hw,hd,hz⟩ := ih
    simp only [sampleLoop, List.map_cons, List.prod_cons, List.length_cons]
    set s := sampleLoop t xs
    have hstep : (sampleStep t a s).weightNum = s.weightNum*((a:ℤ)+1) := rfl
    have dstep : (sampleStep t a s).denNum =
        s.denNum*((a:ℤ)+1)*(1+(t:ℤ)*t) := rfl
    constructor
    · rw [hstep]
      push_cast
      rw [hw,mul_comm]
    constructor
    · rw [dstep, hstep]
      push_cast
      rw [hd,pow_succ _ xs.length]
      ring
    · rw [step_value, dstep, hz]
      push_cast
      ring

/-- The executable routine produces both the cleared value of R and the weight.
The count includes the construction of the denominator and both coordinates. -/
theorem sampleData_spec {m : ℕ} (a : Fin m → ℕ) (t : ℕ) :
    let s := sampleData a t
    (s.weightNum : ℝ) = weight (fun i => (a i : ℝ)) ∧
    (s.denNum : ℝ) = weight (fun i => (a i : ℝ)) * (1 + (t:ℝ)^2)^m ∧
    (s.realNum : ℂ) + (s.imagNum : ℂ)*Complex.I =
      (s.denNum : ℂ) * siteProduct (fun i => (a i : ℝ)) (cayley t) ∧ s.ops ≤ 40*m := by
  have hl := sampleLoop_spec t (List.ofFn a)
  simp only [List.map_ofFn, List.length_ofFn, Fin.prod_ofFn] at hl
  obtain ⟨hw,hd,hz⟩ := hl
  dsimp only [sampleData]
  refine ⟨hw, ?_, hz, ?_⟩
  · exact hd.trans (congrArg (fun x : ℝ => x * (1+(t:ℝ)^2)^m) hw)
  · rw [sampleLoop_ops,List.length_ofFn]
    omega

private theorem sample_register_bound {n L : ℕ} (b : Fin n → ℕ) (hb : ∀ i, 1 ≤ b i)
    (hn : n ≤ L) (hs : ∀ i, (b i:ℝ) + 1 ≤ 2^L) (t : ℕ) (ht : (t:ℝ)+1 ≤ 2^L) :
    let s := sampleData b t
    let B := (2:ℝ)^(4*L^2)
    1 ≤ (s.weightNum:ℝ) ∧ (s.weightNum:ℝ) ≤ B ∧
    1 ≤ (s.denNum:ℝ) ∧ (s.denNum:ℝ) ≤ B ∧
    ‖(s.realNum:ℂ) + (s.imagNum:ℂ)*Complex.I‖ ≤ B^2 := by
  dsimp only
  obtain ⟨hw,hd,hz,_⟩ := sampleData_spec b t
  let W := weight (fun i => (b i:ℝ))
  have hw₁ : 1 ≤ W := by
    simpa [W,weight] using Finset.prod_le_prod (s := Finset.univ)
      (f := fun _ : Fin n => (1:ℝ)) (g := fun i => (b i:ℝ) + 1)
      (fun _ _ => zero_le_one) (fun _ _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hw₂ : W ≤ ((2:ℝ)^L)^n := by
    calc
      _ ≤ ∏ _ : Fin n, (2:ℝ)^L :=
        Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hs i)
      _ = _ := by simp
  have ht₁ : 1 ≤ 1+(t:ℝ)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have ht₂ : 1+(t:ℝ)^2 ≤ ((2:ℝ)^L)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 2)
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hwd : W ≤ W * (1+(t:ℝ)^2)^n :=
    le_mul_of_one_le_right (zero_le_one.trans hw₁) (one_le_pow₀ ht₁)
  have hd₂ : W * (1+(t:ℝ)^2)^n ≤ (2:ℝ)^(4*L^2) := by
    calc
      _ ≤ ((2:ℝ)^L)^n * (((2:ℝ)^L)^2)^n :=
        mul_le_mul hw₂ (pow_le_pow_left₀ (by positivity) ht₂ n) (by positivity) (by positivity)
      _ ≤ _ := by
        simp only [← pow_mul, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
        nlinarith only [Nat.mul_le_mul_left L hn, Nat.zero_le (L^2)]
  have h₁ : 1 ≤ ((sampleData b t).denNum:ℝ) := (hw₁.trans hwd).trans_eq hd.symm
  have h₂ := hwd.trans hd₂
  have h₃ : ((sampleData b t).denNum:ℝ) ≤ (2:ℝ)^(4*L^2) := hd.trans_le hd₂
  refine ⟨hw₁.trans_eq hw.symm, hw.trans_le h₂, h₁, h₃, ?_⟩
  have hb' (i : Fin n) : 1 ≤ (b i:ℝ) := by exact_mod_cast hb i
  have hR := siteProduct_le_weight hb' (cayley_unit t)
  rw [hz,norm_mul,← Complex.ofReal_intCast,Complex.norm_of_nonneg (zero_le_one.trans h₁),sq]
  exact mul_le_mul h₃ (hR.trans h₂) (norm_nonneg _) (by positivity)

private theorem entry_bound {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    (a i:ℝ)+1 ≤ 2^inputLength a := by
  have hbit : (a i:ℝ)+1 ≤ 2^(a i).size := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_size_self (a i))
  apply hbit.trans
  apply pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
  have hi := Finset.single_le_sum (f := fun j => (a j).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold inputLength
  exact hi.trans (Nat.le_add_left _ _)

private theorem parameter_bound {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (t : ℕ) (ht : t ≤ 2*m+1) : (t:ℝ)+1 ≤ 2^inputLength a := by
  have hl := inputLength_lower a ha
  have ht' := Nat.lt_two_pow_self (n := inputLength a)
  exact_mod_cast (show t+1 ≤ 2^inputLength a by omega)

/-- Final register bounds in the same units used for denominator clearing. -/
theorem sampleData_bound {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (t : ℕ) (ht : t ≤ 2*m+1) :
    let s := sampleData a t
    1 ≤ (s.weightNum:ℝ) ∧ (s.weightNum:ℝ) ≤ rowSize a ∧
    1 ≤ (s.denNum:ℝ) ∧ (s.denNum:ℝ) ≤ rowSize a ∧
    ‖(s.realNum:ℂ) + (s.imagNum:ℂ)*Complex.I‖ ≤ (rowSize a)^2 := by
  have hl := inputLength_lower a ha
  exact sample_register_bound (L := inputLength a) a ha (by omega)
    (entry_bound a) t (parameter_bound a ha t ht)

/-- Every partial product, including every suffix used by the recursion,
has four integer registers bounded by 2^(8 L²), where L is the input length. -/
theorem sampleLoop_bound {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (t : ℕ) (ht : t ≤ 2*m+1) {xs : List ℕ} (hxs : xs.Sublist (List.ofFn a)) :
    let s := sampleLoop t xs
    let B := (2:ℝ)^(8*(inputLength a)^2)
    |(s.weightNum:ℝ)| ≤ B ∧ |(s.denNum:ℝ)| ≤ B ∧
    |(s.realNum:ℝ)| ≤ B ∧ |(s.imagNum:ℝ)| ≤ B := by
  have hl := inputLength_lower a ha
  have hlen := hxs.length_le
  rw [List.length_ofFn] at hlen
  have hget (i : Fin xs.length) : ∃ j, a j = xs.get i :=
    (List.mem_ofFn' a _).mp (hxs.subset (List.get_mem xs i))
  have hb (i : Fin xs.length) : 1 ≤ xs.get i := by
    obtain ⟨j,hj⟩ := hget i
    rw [← hj]
    exact ha j
  have hs (i : Fin xs.length) : (xs.get i:ℝ)+1 ≤ 2^inputLength a := by
    obtain ⟨j,hj⟩ := hget i
    rw [← hj]
    exact entry_bound a j
  have h := sample_register_bound (L := inputLength a) xs.get hb (by omega)
    hs t (parameter_bound a ha t ht)
  simp only [sampleData,List.ofFn_get] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have he : ((2:ℝ)^(4*(inputLength a)^2))^2 = (2:ℝ)^(8*(inputLength a)^2) := by
    rw [← pow_mul]
    congr 1
    ring
  have hB := (le_self_pow₀ (rowSize_one_le a) (by decide : (2:ℕ) ≠ 0)).trans_eq he
  rw [he] at h₅
  dsimp only
  rw [abs_of_nonneg (zero_le_one.trans h₁),abs_of_nonneg (zero_le_one.trans h₃)]
  refine ⟨h₂.trans hB,h₄.trans hB,?_,?_⟩
  · simpa using (Complex.abs_re_le_norm _).trans h₅
  · simpa using (Complex.abs_im_le_norm _).trans h₅

end Hinf

end

/-! ## IntegerTrace -/
section


namespace Hinf

/-- Inputs available to the arithmetic for one row update. -/
inductive SampleRead (t a : ℕ) (s : SampleState) : ℤ → Prop where
  | one : SampleRead t a s 1
  | two : SampleRead t a s 2
  | param : SampleRead t a s (t:ℤ)
  | entry : SampleRead t a s (a:ℤ)
  | weight : SampleRead t a s s.weightNum
  | den : SampleRead t a s s.denNum
  | real : SampleRead t a s s.realNum
  | imag : SampleRead t a s s.imagNum

/-- A computation of one signed integer. The first index counts operations.
Every source and every computed result has absolute value at most 2^bits. -/
inductive SampleArithmetic (t a : ℕ) (s : SampleState) (bits : ℕ) : ℕ → ℤ → Prop where
  | read {z : ℤ} (src : SampleRead t a s z) (bound : z.natAbs ≤ 2^bits) :
      SampleArithmetic t a s bits 0 z
  | add {n m : ℕ} {x y : ℤ}
      (left : SampleArithmetic t a s bits n x) (right : SampleArithmetic t a s bits m y)
      (bound : (x+y).natAbs ≤ 2^bits) : SampleArithmetic t a s bits (n+m+1) (x+y)
  | sub {n m : ℕ} {x y : ℤ}
      (left : SampleArithmetic t a s bits n x) (right : SampleArithmetic t a s bits m y)
      (bound : (x-y).natAbs ≤ 2^bits) : SampleArithmetic t a s bits (n+m+1) (x-y)
  | mul {n m : ℕ} {x y : ℤ}
      (left : SampleArithmetic t a s bits n x) (right : SampleArithmetic t a s bits m y)
      (bound : (x*y).natAbs ≤ 2^bits) : SampleArithmetic t a s bits (n+m+1) (x*y)

structure SampleStepTrace (bits t a : ℕ) (s : SampleState) : Prop where
  weight : SampleArithmetic t a s bits 2 (sampleStep t a s).weightNum
  den : SampleArithmetic t a s bits 5 (sampleStep t a s).denNum
  real : SampleArithmetic t a s bits 10 (sampleStep t a s).realNum
  imag : SampleArithmetic t a s bits 10 (sampleStep t a s).imagNum
  cost : (sampleStep t a s).ops = s.ops + (2+5+10+10)

inductive SampleLoopTrace (bits t : ℕ) : List ℕ → Prop where
  | nil : SampleLoopTrace bits t []
  | cons {a : ℕ} {xs : List ℕ}
      (tail : SampleLoopTrace bits t xs) (step : SampleStepTrace bits t a (sampleLoop t xs)) :
      SampleLoopTrace bits t (a::xs)

private structure SampleSafe (t a : ℕ) (s : SampleState) (b n : ℕ) (z : ℤ) : Prop where
  size : z.natAbs ≤ 2^(b*(n+1))
  run : ∀ k, n ≤ k → SampleArithmetic t a s (b*(k+1)) n z

namespace SampleSafe

variable {t a b n m : ℕ} {s : SampleState} {x y : ℤ}

private theorem liftBound {u : ℕ} (h : u ≤ 2^(b*(n+1))) (k : ℕ) (hk : n ≤ k) :
    u ≤ 2^(b*(k+1)) :=
  h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b (Nat.succ_le_succ hk)))

private theorem read (src : SampleRead t a s x) (h : x.natAbs ≤ 2^b) :
    SampleSafe t a s b 0 x := by
  have h' : x.natAbs ≤ 2^(b*(0+1)) := by simpa using h
  exact ⟨h', fun k hk => .read src (liftBound h' k hk)⟩

private theorem plusBound (hb : 1 ≤ b) (hx : SampleSafe t a s b n x)
    (hy : SampleSafe t a s b m y) : x.natAbs + y.natAbs ≤ 2^(b*(n+m+1+1)) := by
  rw [show b*(n+m+1+1) = b*(n+1)+b*(m+1) by ring, pow_add]
  apply (Nat.add_le_add hx.size hy.size).trans
  have h2 (j : ℕ) : 2 ≤ (2:ℕ)^(b*(j+1)) := by
    exact Nat.pow_le_pow_right (n := 2) (by decide)
      (show 1 ≤ b*(j+1) by exact Nat.mul_pos hb (Nat.succ_pos _))
  nlinarith only [Nat.mul_le_mul_left (2^(b*(n+1))) (h2 m),
    Nat.mul_le_mul_right (2^(b*(m+1))) (h2 n)]

private theorem add (hx : SampleSafe t a s b n x) (hy : SampleSafe t a s b m y) (hb : 1 ≤ b) :
    SampleSafe t a s b (n+m+1) (x+y) := by
  have h := (Int.natAbs_add_le x y).trans (plusBound hb hx hy)
  exact ⟨h,fun k hk => .add (hx.run k (by omega)) (hy.run k (by omega)) (liftBound h k hk)⟩

private theorem sub (hx : SampleSafe t a s b n x) (hy : SampleSafe t a s b m y) (hb : 1 ≤ b) :
    SampleSafe t a s b (n+m+1) (x-y) := by
  have h := (Int.natAbs_sub_le x y).trans (plusBound hb hx hy)
  exact ⟨h,fun k hk => .sub (hx.run k (by omega)) (hy.run k (by omega)) (liftBound h k hk)⟩

private theorem mul (hx : SampleSafe t a s b n x) (hy : SampleSafe t a s b m y) :
    SampleSafe t a s b (n+m+1) (x*y) := by
  have h : (x*y).natAbs ≤ 2^(b*(n+m+1+1)) := by
    rw [Int.natAbs_mul,show b*(n+m+1+1) = b*(n+1)+b*(m+1) by ring, pow_add]
    exact Nat.mul_le_mul hx.size hy.size
  exact ⟨h,fun k hk => .mul (hx.run k (by omega)) (hy.run k (by omega)) (liftBound h k hk)⟩

end SampleSafe

private theorem sampleStep_trace {b t a : ℕ} {s : SampleState}
    (hb : 1 ≤ b) (ht : t ≤ 2^b) (ha : a ≤ 2^b)
    (hw : s.weightNum.natAbs ≤ 2^b) (hd : s.denNum.natAbs ≤ 2^b)
    (hr : s.realNum.natAbs ≤ 2^b) (hi : s.imagNum.natAbs ≤ 2^b) :
    SampleStepTrace (b*11) t a s := by
  have read (x : ℤ) (src : SampleRead t a s x) (hx : x.natAbs ≤ 2^b) :
      SampleSafe t a s b 0 x := SampleSafe.read src hx
  have h2 : 2 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (n := 2) (by decide) hb
  have one := read 1 .one (by change 1 ≤ 2^b; omega)
  have two := read 2 .two h2
  have u := read t .param ht
  have v := read a .entry ha
  have w := read _ .weight hw
  have d := read _ .den hd
  have r := read _ .real hr
  have i := read _ .imag hi
  have b' := v.add one hb
  have sq := u.mul u
  have x := two.mul (one.sub (v.mul sq) hb)
  have y := (two.mul u).mul b'
  exact ⟨(w.mul b').run 10 (by decide),
    ((d.mul b').mul (one.add sq hb)).run 10 (by decide),
    ((x.mul r).sub (y.mul i) hb).run 10 (by decide),
    ((y.mul r).add (x.mul i) hb).run 10 (by decide), rfl⟩

/-- The integer sample routine admits a 27m-operation evaluation, using
at most 88 L² + 1 magnitude bits even for the temporary arithmetic values. -/
theorem sampleData_trace {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (t : ℕ) (ht : t ≤ 2*m+1) :
    SampleLoopTrace (88*(inputLength a)^2) t (List.ofFn a) ∧ (sampleData a t).ops = 27*m := by
  let b := 8*(inputLength a)^2
  have hl := inputLength_lower a ha
  have hb : inputLength a ≤ b := by
    have h : inputLength a ≤ (inputLength a)^2 := Nat.le_self_pow (by decide) _
    unfold b
    omega
  have ht' : t ≤ 2^b := by
    have h := Nat.lt_two_pow_self (n := b)
    omega
  have absBound (z : ℤ) (h : |(z:ℝ)| ≤ 2^b) : z.natAbs ≤ 2^b := by
    have hh : (z.natAbs:ℝ) ≤ 2^b := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      exact h
    exact_mod_cast hh
  have loop (xs : List ℕ) (hxs : xs.Sublist (List.ofFn a)) : SampleLoopTrace (b*11) t xs := by
    induction xs with
    | nil => exact .nil
    | cons v xs ih =>
      have hsub := List.sublist_of_cons_sublist hxs
      obtain ⟨j,hj⟩ := (List.mem_ofFn' a v).mp (List.mem_of_cons_sublist hxs)
      have hv : v ≤ 2^b := by
        rw [← hj]
        have hbit := Finset.single_le_sum (f := fun i => (a i).size)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        apply (Nat.lt_size_self _).le.trans
        apply Nat.pow_le_pow_right (by decide)
        apply le_trans _ hb
        unfold inputLength
        exact hbit.trans (Nat.le_add_left _ _)
      obtain ⟨hw,hd,hr,hi⟩ := sampleLoop_bound a ha t ht hsub
      exact .cons (ih hsub) (sampleStep_trace (by omega : 1 ≤ b) ht' hv
        (absBound _ hw) (absBound _ hd) (absBound _ hr) (absBound _ hi))
  constructor
  · rw [show 88*(inputLength a)^2 = b*11 by unfold b; ring]
    exact loop _ (List.Sublist.refl _)
  · rw [sampleData,sampleLoop_ops,List.length_ofFn]

end Hinf

end

/-! ## RootParams -/
section




namespace Hinf

def weightBits {m : ℕ} (a : Fin m → ℕ) (k : ℕ) : ℕ :=
  40*(inputLength a)^2 + 4*k

/-- The two endpoints followed by the Cayley parameters 1 through 2m+1. -/
abbrev SiteIndex (m : ℕ) := Bool ⊕ Fin (2*m+1)

noncomputable def sitePoint {m : ℕ} : SiteIndex m → ℂ
  | .inl false => 1
  | .inl true => -1
  | .inr t => cayley ((t.val:ℝ)+1)

theorem positive_point {m : ℕ} (t : Fin (2*m+1)) :
    sitePoint (.inr t : SiteIndex m) ∈ positiveSites m :=
  Finset.mem_image.mpr ⟨t.val,Finset.mem_range.mpr t.isLt,rfl⟩

noncomputable def sampleAt {m : ℕ} (p : SiteIndex m) : ↥(sampleSites m) :=
  ⟨sitePoint p, by
    rcases p with (_|_)|t
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (positive_point t))⟩

theorem sampleAt_surjective {m : ℕ} : Function.Surjective (@sampleAt m) := by
  rintro ⟨q,hq⟩
  simp only [sampleSites, Finset.mem_insert] at hq
  rcases hq with rfl | rfl | hq
  · exact ⟨.inl false, rfl⟩
  · exact ⟨.inl true, rfl⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
  exact ⟨.inr ⟨t,Finset.mem_range.mp ht⟩,rfl⟩

/-- The endpoint programs only need the parity of the order. -/
def preparedSample {m : ℕ} (a : Fin m → ℕ) : SiteIndex m → SampleState
  | .inl false => { weightNum := 1, denNum := 1, realNum := 1, imagNum := 0, ops := 0 }
  | .inl true => { weightNum := 1, denNum := 1, realNum := (-1)^m, imagNum := 0, ops := 0 }
  | .inr t => sampleData a (t.val+1)

noncomputable def SampleState.point (s : SampleState) : ℂ :=
  (s.realNum:ℂ) + (s.imagNum:ℂ)*Complex.I

private theorem site_parameters {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (p : SiteIndex m) :
    let s := preparedSample a p
    let E := (s.denNum:ℝ)
    let H := (s.weightNum:ℝ)
    let Z := s.point
    let q := sitePoint p
    1 ≤ E ∧ 1 ≤ H ∧ E ≤ rowSize a ∧ H ≤ rowSize a ∧ 0 < ‖Z‖ ∧ ‖Z‖ ≤ (rowSize a)^2 ∧
      siteDirection (fun j => (a j:ℝ)) q = Z / (‖Z‖:ℂ) ∧
      siteLo (fun j => (a j:ℝ)) q = ‖Z‖ / (E*H^2) ∧
      siteHi (fun j => (a j:ℝ)) q = H^4 * ‖Z‖ / (E*H^2) := by
  have ha' (j : Fin m) : 1 ≤ (a j:ℝ) := by exact_mod_cast ha j
  have hR := rowSize_one_le a
  rcases p with (_|_)|t
  · simp [sitePoint,preparedSample,SampleState.point,siteDirection,siteLo,siteHi,hR,one_le_pow₀ hR]
  · simp [sitePoint,preparedSample,SampleState.point,siteDirection,siteLo,siteHi,hR,one_le_pow₀ hR,
      norm_pow]
  · let s := sampleData a (t.val+1)
    let D := (s.denNum:ℝ)
    let H := (s.weightNum:ℝ)
    let q := sitePoint (.inr t : SiteIndex m)
    let R := siteProduct (fun j => (a j:ℝ)) q
    obtain ⟨hH,hH',hD,hD',hZ'⟩ := sampleData_bound a ha (t.val+1) t.isLt
    obtain ⟨heH,_,heZ,_⟩ := sampleData_spec a (t.val+1)
    have hu : ‖q‖ = 1 := (positiveSites_spec m).2.1 _ (positive_point t)
    have he : ¬(q = 1 ∨ q = -1) := not_or.mpr ((positiveSites_spec m).2.2.2.1 _ (positive_point t))
    have hRpos : 0 < ‖R‖ := siteProduct_pos ha' hu
    have hDp : 0 < D := one_pos.trans_le hD
    have hHp : 0 < H := one_pos.trans_le hH
    have heZ' : s.point = (D:ℂ)*R := by
      rw [Nat.cast_add,Nat.cast_one] at heZ
      rw [show D = (s.denNum:ℝ) from rfl, Complex.ofReal_intCast]
      exact heZ
    have hn : ‖s.point‖ = D * ‖R‖ := by
      rw [heZ',norm_mul,Complex.norm_of_nonneg hDp.le]
    change H = _ at heH
    refine ⟨hD,hH,hD',hH',?_,hZ',?_,?_,?_⟩
    · exact (mul_pos hDp hRpos).trans_eq hn.symm
    · change siteDirection _ q = s.point / (‖s.point‖:ℂ)
      rw [siteDirection,if_neg he,hn,Complex.ofReal_mul,heZ']
      exact (mul_div_mul_left R (‖R‖:ℂ) (Complex.ofReal_ne_zero.mpr hDp.ne')).symm
    · change siteLo _ q = ‖s.point‖ / (D*H^2)
      rw [siteLo,if_neg he,hn,← heH]
      exact (mul_div_mul_left ‖R‖ (H^2) hDp.ne').symm
    · change siteHi _ q = H^4 * ‖s.point‖ / (D*H^2)
      rw [siteHi,if_neg he,hn,← heH]
      change ‖R‖ * H^2 = _
      field_simp

/-- A single oriented test has signed threshold x*‖r+iu‖/E. -/
structure TestData where
  E : ℤ
  x : ℤ
  r : ℤ
  u : ℤ

noncomputable def TestData.point (s : TestData) : ℂ :=
  (s.r:ℂ) + (s.u:ℂ)*Complex.I

def makeTest (s : SampleState) (j : Fin 4) : TestData :=
  let E := s.denNum * s.weightNum^2
  if j = 0 then ⟨E,1,s.realNum,s.imagNum⟩
  else if j = 1 then ⟨E,-s.weightNum^4,-s.realNum,-s.imagNum⟩
  else if j = 2 then ⟨E,0,-s.imagNum,s.realNum⟩
  else ⟨E,0,s.imagNum,-s.realNum⟩

private theorem test_parameters {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (p : SiteIndex m) (j : Fin 4) :
    let d := makeTest (preparedSample a p) j
    let E := (d.E:ℝ)
    let x := (d.x:ℝ)
    let Z := d.point
    1 ≤ E ∧ E ≤ (rowSize a)^3 ∧ |x| ≤ (rowSize a)^4 ∧ 0 < ‖Z‖ ∧ ‖Z‖ ≤ (rowSize a)^2 ∧
      sampleDir (fun i => (a i:ℝ)) (sampleAt p,j) = Z / (‖Z‖:ℂ) ∧
      sampleBound (fun i => (a i:ℝ)) (sampleAt p,j) = x * ‖Z‖ / E := by
  let s := preparedSample a p
  let D := (s.denNum:ℝ)
  let H := (s.weightNum:ℝ)
  let Z := s.point
  let q := sitePoint p
  let b := fun i => (a i:ℝ)
  obtain ⟨hD,hH,hD',hH',hZ,hZ',hv,hl,hh⟩ := site_parameters a ha p
  have hR := rowSize_one_le a
  have h₂ : 1 ≤ D*H^2 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH)
  have h₃ : D*H^2 ≤ (rowSize a)^3 := by
    rw [show (3:ℕ) = 1+2 from rfl, pow_add, pow_one]
    exact mul_le_mul hD' (pow_le_pow_left₀ (zero_le_one.trans hH) hH' _) (sq_nonneg _)
      (zero_le_one.trans hR)
  have he : (makeTest s j).E = s.denNum * s.weightNum^2 := by
    simp only [makeTest]; split_ifs <;> rfl
  dsimp only
  change (1:ℝ) ≤ ((makeTest s j).E:ℝ) ∧ ((makeTest s j).E:ℝ) ≤ (rowSize a)^3 ∧ _
  rw [he,Int.cast_mul,Int.cast_pow]
  refine ⟨h₂,h₃,?_⟩
  let W := (makeTest s j).point
  let x := ((makeTest s j).x:ℝ)
  change |x| ≤ (rowSize a)^4 ∧ 0 < ‖W‖ ∧ ‖W‖ ≤ (rowSize a)^2 ∧
      (if j = 0 then siteDirection b q else if j = 1 then -(siteDirection b q) else
        if j = 2 then Complex.I * siteDirection b q else -(Complex.I * siteDirection b q)) =
          W / (‖W‖:ℂ) ∧
      (if j = 0 then siteLo b q else if j = 1 then -(siteHi b q) else 0) = x * ‖W‖ / (D*H^2)
  by_cases hj : j = 0
  · have hw : W = Z := by simp [W,makeTest,hj,Z,TestData.point,SampleState.point]
    have hx : x = 1 := by simp [x,makeTest,hj]
    rw [if_pos hj,if_pos hj,hw,hx,abs_one,one_mul]
    exact ⟨one_le_pow₀ hR,hZ,hZ',hv,hl⟩
  rw [if_neg hj, if_neg hj]
  by_cases hj' : j = 1
  · have hw : W = -Z := by
      simp only [W,makeTest,if_neg hj,if_pos hj',Z,TestData.point,SampleState.point,Int.cast_neg]
      ring
    have hx : x = -H^4 := by simp [x,makeTest,hj',H]
    rw [if_pos hj',if_pos hj',hw,hx,norm_neg,abs_neg,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hH) _),neg_div,neg_mul,neg_div]
    exact ⟨pow_le_pow_left₀ (zero_le_one.trans hH) hH' _,hZ,hZ',congrArg Neg.neg hv,congrArg Neg.neg hh⟩
  have hx : x = 0 := by by_cases h : j = 2 <;> simp [x,makeTest,hj,hj',h]
  rw [if_neg hj',if_neg hj',hx,abs_zero,zero_mul,zero_div]
  have hn : ‖Complex.I * Z‖ = ‖Z‖ := by rw [norm_mul,Complex.norm_I,one_mul]
  have hv' : Complex.I * siteDirection b q = (Complex.I * Z) / (‖Z‖:ℂ) := by
    rw [mul_div_assoc]; exact congrArg (Complex.I * ·) hv
  have hb : (0:ℝ) ≤ (rowSize a)^4 := zero_le_one.trans (one_le_pow₀ hR)
  by_cases hj'' : j = 2
  · have hw : W = Complex.I*Z := by
      simp only [W,makeTest,if_neg hj,if_neg hj',if_pos hj'',Z,TestData.point,SampleState.point]
      apply Complex.ext <;> simp
    rw [if_pos hj'',hw,hn]
    exact ⟨hb,hZ,hZ',hv',rfl⟩
  · have hw : W = -(Complex.I*Z) := by
      simp only [W,makeTest,if_neg hj,if_neg hj',if_neg hj'',Z,TestData.point,SampleState.point]
      apply Complex.ext <;> simp
    rw [if_neg hj'',hw,norm_neg,hn,neg_div]
    exact ⟨hb,hZ,hZ',congrArg Neg.neg hv',rfl⟩

private theorem clear_height {E x T : ℝ} (hE : 0 < E) (hT : 0 < T)
    {Z : ℂ} (hZ : 0 < ‖Z‖) :
    (height (1/T) (x*‖Z‖/E) : ℂ) * (Z / (‖Z‖:ℂ)) =
      ((((T*x:ℝ):ℂ) * Z) + (((E*(T^3-1):ℝ):ℂ) * Z)/(‖Z‖:ℂ)) / ((E*T^3:ℝ):ℂ) := by
  have h₁ := Complex.ofReal_ne_zero.mpr hE.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hT.ne'
  have h₃ := Complex.ofReal_ne_zero.mpr hZ.ne'
  unfold height
  push_cast
  field_simp
  ring

structure FloorData where
  A : ℤ
  B : ℤ
  C : ℕ
  D : ℕ

def FloorData.Valid (s : FloorData) (bits : ℕ) (x : ℝ) : Prop :=
  0 < s.C ∧ 0 < s.D ∧ |(s.A:ℝ)| ≤ 2^bits ∧ |(s.B:ℝ)| ≤ 2^bits ∧
    (s.C:ℝ) ≤ 2^bits ∧ (s.D:ℝ) ≤ 2^bits ∧
    x = ((s.A:ℝ) + (s.B:ℝ)/Real.sqrt s.C)/(s.D:ℝ)

/-- Integer input to a single floor computation, before grid scaling. -/
def rawFloor (d : TestData) (k : ℕ) (v : ℤ) : FloorData :=
  let T := (2:ℤ)^k
  ⟨T*d.x*v,d.E*(T^3-1)*v,(d.r^2+d.u^2).natAbs,(d.E*T^3).natAbs⟩

private theorem rawFloor_valid {m : ℕ} (a : Fin m → ℕ) (k : ℕ)
    (d : TestData) (v : ℤ)
    (hE : 1 ≤ (d.E:ℝ)) (hE' : (d.E:ℝ) ≤ (rowSize a)^3) (hx : |(d.x:ℝ)| ≤ (rowSize a)^4)
    (hZ : 0 < ‖d.point‖) (hZ' : ‖d.point‖ ≤ (rowSize a)^2) (hv : |(v:ℝ)| ≤ ‖d.point‖) :
    let T := (2:ℝ)^k
    (rawFloor d k v).Valid (weightBits a k)
      ((T*d.x*v + (d.E:ℝ)*(T^3-1)*v/‖d.point‖)/(d.E*T^3)) := by
  let R := rowSize a
  let T := (2:ℝ)^k
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht0 := one_pos.trans_le ht
  have hE0 := one_pos.trans_le hE
  have hR : 1 ≤ R := rowSize_one_le a
  have hR0 := one_pos.trans_le hR
  have hmax : (2:ℝ)^(weightBits a k) = R^10*T^4 := by
    unfold R T rowSize weightBits
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    ring
  have hc : ((rawFloor d k v).C:ℝ) = ‖d.point‖^2 := by
    dsimp only [rawFloor]
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_pow,Int.cast_pow,
      abs_of_nonneg (by positivity),← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [TestData.point,sq]
  have hd : ((rawFloor d k v).D:ℝ) = (d.E:ℝ)*T^3 := by
    dsimp only [rawFloor]
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    push_cast
    exact abs_of_pos (mul_pos hE0 (pow_pos ht0 _))
  have ha : ((rawFloor d k v).A:ℝ) = T*d.x*v := by simp [rawFloor,T]
  have hb : ((rawFloor d k v).B:ℝ) = (d.E:ℝ)*(T^3-1)*v := by simp [rawFloor,T]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (pow_pos hZ 2).trans_eq hc.symm
  · exact_mod_cast (mul_pos hE0 (pow_pos ht0 3)).trans_eq hd.symm
  · rw [ha,abs_mul,abs_mul,abs_of_pos ht0,hmax]
    calc
      _ ≤ T*R^4*R^2 := mul_le_mul (mul_le_mul_of_nonneg_left hx ht0.le) (hv.trans hZ')
        (abs_nonneg _) (by positivity)
      _ = R^6*T^1 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hR (by decide))
        (pow_le_pow_right₀ ht (by decide)) (by positivity) (by positivity)
  · have ht' : 1 ≤ T^3 := one_le_pow₀ ht
    rw [hb,abs_mul,abs_of_nonneg (mul_nonneg hE0.le (sub_nonneg.mpr ht')),hmax]
    calc
      _ ≤ R^3*T^3*R^2 := mul_le_mul
        (mul_le_mul hE' (sub_le_self _ zero_le_one) (sub_nonneg.mpr ht') (by positivity))
        (hv.trans hZ') (abs_nonneg _) (by positivity)
      _ = R^5*T^3 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hR (by decide))
        (pow_le_pow_right₀ ht (by decide)) (by positivity) (by positivity)
  · rw [hc,hmax]
    calc
      _ ≤ (R^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hZ' _
      _ ≤ R^10 := by rw [← pow_mul]; exact pow_le_pow_right₀ hR (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
  · rw [hd,hmax]
    exact mul_le_mul (hE'.trans (pow_le_pow_right₀ hR (by decide)))
      (pow_le_pow_right₀ ht (by decide)) (by positivity) (by positivity)
  · dsimp only
    rw [ha,hb,hc,hd,Real.sqrt_sq hZ.le]

theorem rawFloors_valid {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (p : SiteIndex m) (j : Fin 4) (k : ℕ) :
    let d := makeTest (preparedSample a p) j
    let i := (sampleAt p,j)
    let z := (height (dyadic k) (sampleBound (fun t => (a t:ℝ)) i) : ℂ) *
      sampleDir (fun t => (a t:ℝ)) i
    (rawFloor d k d.r).Valid (weightBits a k) z.re ∧
      (rawFloor d k d.u).Valid (weightBits a k) z.im := by
  let d := makeTest (preparedSample a p) j
  obtain ⟨hE,hE',hx,hZ,hZ',hv,hb⟩ := test_parameters a ha p j
  have he : (dyadic k:ℝ) = 1/(2:ℝ)^k := by
    unfold dyadic
    push_cast
    rw [div_pow,one_pow]
  have hr : d.point.re = (d.r:ℝ) := by simp [TestData.point]
  have hi : d.point.im = (d.u:ℝ) := by simp [TestData.point]
  have hT : 0 < (2:ℝ)^k := by positivity
  have heq := clear_height (x := (d.x:ℝ)) (one_pos.trans_le hE) hT hZ
  dsimp only
  rw [hv,hb,he,heq]
  have hr' := rawFloor_valid a k d d.r hE hE' hx hZ hZ'
    (by rw [←hr]; exact Complex.abs_re_le_norm _)
  have hi' := rawFloor_valid a k d d.u hE hE' hx hZ hZ'
    (by rw [←hi]; exact Complex.abs_im_le_norm _)
  constructor
  · simp only [Complex.div_ofReal_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have hr'' : (makeTest (preparedSample a p) j).point.re = (d.r:ℝ) := hr
    rw [hr'']
    exact hr'
  · simp only [Complex.div_ofReal_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    have hi'' : (makeTest (preparedSample a p) j).point.im = (d.u:ℝ) := hi
    rw [hi'']
    exact hi'

/-- Each coordinate of the ideal weight uses one square root, with polynomial
bit bounds for the four integer parameters. -/
theorem ideal_weight_surd {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (i : ↥(sampleSites m) × Fin 4) (k : ℕ) :
    let z := (height (dyadic k) (sampleBound (fun j => (a j:ℝ)) i) : ℂ) *
      sampleDir (fun j => (a j:ℝ)) i
    SurdBound (weightBits a k) z.re ∧ SurdBound (weightBits a k) z.im := by
  obtain ⟨q,j⟩ := i
  obtain ⟨p,rfl⟩ := sampleAt_surjective q
  obtain ⟨h₁,h₂⟩ := rawFloors_valid a ha p j k
  let d := makeTest (preparedSample a p) j
  let u := rawFloor d k d.r
  let v := rawFloor d k d.u
  exact ⟨⟨u.A,u.B,u.C,u.D,h₁⟩,⟨v.A,v.B,v.C,v.D,h₂⟩⟩

end Hinf

end

/-! ## Weights -/
section



namespace Hinf

/-- Scale a single radical expression to an integer grid. -/
def FloorData.scaled (u : FloorData) (k : ℕ) : FloorData :=
  ⟨(2:ℤ)^k*u.A,(2:ℤ)^k*u.B,u.C,u.D⟩

def FloorData.Bounded (u : FloorData) (bits : ℕ) : Prop :=
  u.A.natAbs ≤ 2^bits ∧ u.B.natAbs ≤ 2^bits ∧ 0 < u.C ∧ u.C ≤ 2^bits ∧
    0 < u.D ∧ u.D ≤ 2^bits

def FloorData.eval (u : FloorData) (bits : ℕ) : ℤ :=
  boundedSurdFloor bits u.A u.B u.C u.D

theorem FloorData.scaled_valid {u : FloorData} {bits : ℕ} {x : ℝ}
    (h : u.Valid bits x) (k : ℕ) :
    (u.scaled k).Valid (k+bits) ((2:ℝ)^k*x) := by
  obtain ⟨hc,hd,ha,hb,hc',hd',rfl⟩ := h
  refine ⟨hc,hd,?_,?_,?_,?_,?_⟩
  · dsimp only [scaled]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k), pow_add]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  · dsimp only [scaled]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k), pow_add]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · exact hc'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact hd'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · dsimp only [scaled]
    push_cast
    rw [← mul_div_assoc, mul_add, ← mul_div_assoc]

theorem FloorData.correct {u : FloorData} {bits : ℕ} {x : ℝ}
    (h : u.Valid bits x) : u.Bounded bits ∧ u.eval bits = ⌊x⌋ := by
  obtain ⟨hc,hd,ha,hb,hc',hd',rfl⟩ := h
  have aux (n : ℤ) (hn : |(n:ℝ)| ≤ 2^bits) : n.natAbs ≤ 2^bits := by
    have hh : (n.natAbs:ℝ) ≤ 2^bits := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hn
    exact_mod_cast hh
  have hB := aux _ hb
  have hC : u.C ≤ 2^bits := by exact_mod_cast hc'
  exact ⟨⟨aux _ ha,hB,hc,hC,hd,by exact_mod_cast hd'⟩,
    (boundedSurdFloor_eq u.A u.B u.C u.D hB hC).trans (surdFloor_eq _ _ _ _ hc hd)⟩

theorem FloorData.resources {u : FloorData} {bits : ℕ} (h : u.Bounded bits) :
    (u.A*(u.C:ℤ)).natAbs ≤ 2^(2*bits) ∧ u.B.natAbs^2*u.C ≤ 2^(3*bits) ∧
      u.D*u.C ≤ 2^(2*bits) ∧ (u.eval bits).natAbs ≤ 2^(3*bits+2) ∧
      SqrtTrace (u.B.natAbs^2*u.C) (2^(6*bits+2)) (3*bits+1) 0 (u.B.natAbs^2*u.C).sqrt := by
  obtain ⟨ha,hb,_,hc,_,hd⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := surdFloor_size ha hb hc hd
  rw [eval,boundedSurdFloor_eq _ _ _ _ hb hc]
  exact ⟨h₁,h₂,h₃,h₄,boundedSurdFloor_trace hb hc⟩

def roundingBits {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  4*precision a+2+weightBits a (precision a)

theorem roundingBits_le {m : ℕ} (a : Fin m → ℕ) :
    roundingBits a ≤ 10000*(inputLength a)^4 := by
  have h₁ := precision_le a
  have h₂ : 0 < inputLength a := by unfold inputLength; omega
  have h₃ := Nat.pow_le_pow_right h₂ (show 2 ≤ 4 by decide)
  have h₄ : 0 < (inputLength a)^4 := by positivity
  unfold roundingBits weightBits
  omega

def weightData {m : ℕ} (a : Fin m → ℕ) (p : SiteIndex m) (j : Fin 4) : FloorData × FloorData :=
  let d := makeTest (preparedSample a p) j
  let k := precision a
  ⟨(rawFloor d k d.r).scaled (4*k+2),(rawFloor d k d.u).scaled (4*k+2)⟩

def nonzeroNumerator (r : ℤ) : ℤ := if r = 0 then 1 else r

/-- Computes the signed integer numerators of a weight. The common denominator
for both coordinates is 2^(4*precision a+2). -/
def weightNumerators {m : ℕ} (a : Fin m → ℕ) (p : SiteIndex m) (j : Fin 4) : ℤ × ℤ :=
  let d := weightData a p j
  let bits := roundingBits a
  (nonzeroNumerator (d.1.eval bits),d.2.eval bits)

private theorem grid_repr (k : ℕ) (z : ℂ) :
    gridRound k z =
      ((nonzeroNumerator ⌊(2:ℝ)^(4*k+2)*z.re⌋:ℂ) +
        (⌊(2:ℝ)^(4*k+2)*z.im⌋:ℂ)*Complex.I)/2^(4*k+2) := by
  let x := nonzeroNumerator ⌊(2:ℝ)^(4*k+2)*z.re⌋
  let y := ⌊(2:ℝ)^(4*k+2)*z.im⌋
  change (((x:ℝ)/2^(4*k+2):ℝ):ℂ) + (((y:ℝ)/2^(4*k+2):ℝ):ℂ)*Complex.I =
    ((x:ℂ)+(y:ℂ)*Complex.I)/2^(4*k+2)
  push_cast
  rw [add_div,div_mul_eq_mul_div]

/-- The executable integer program computes exactly the dyadic data used by
the target. Each radical is evaluated within the stated bit budget. -/
theorem rounded_weights_eval {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    (p : SiteIndex m) (j : Fin 4) :
    let d := weightData a p j
    let w := weightNumerators a p j
    d.1.Bounded (roundingBits a) ∧ d.2.Bounded (roundingBits a) ∧
      roundingBits a ≤ 10000*(inputLength a)^4 ∧
      roundedWeights (fun i => (a i:ℝ)) (precision a) (sampleAt p,j) =
        ((w.1:ℂ) + (w.2:ℂ)*Complex.I)/2^(4*precision a+2) := by
  obtain ⟨hr,hi⟩ := rawFloors_valid a ha p j (precision a)
  obtain ⟨hr',hr''⟩ := FloorData.correct (FloorData.scaled_valid hr (4*precision a+2))
  obtain ⟨hi',hi''⟩ := FloorData.correct (FloorData.scaled_valid hi (4*precision a+2))
  refine ⟨hr',hi',roundingBits_le a,?_⟩
  dsimp only [weightNumerators,weightData,roundingBits,roundedWeights]
  rw [hr'',hi'',grid_repr]

/-- No duplicates occur when traversing the two endpoints and the list of
integer parameters. -/
theorem sampleAt_bijective (m : ℕ) : Function.Bijective (@sampleAt m) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨sampleAt_surjective,?_⟩
  have hc : (sampleSites m).card = 2*m+3 := (positiveSites_spec m).1
  simp only [SiteIndex,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,hc]
  omega

/-- Count the integer operations in the sample loop and the comparisons in
the two bisections, allowing recomputation for each of the four orientations.
The constant number of other register operations per test is separate. -/
theorem sample_and_bisection_count {m : ℕ} (a : Fin m → ℕ) :
    (∑ ij : SiteIndex m × Fin 4,
      ((preparedSample a ij.1).ops + 2*(3*roundingBits a+1))) ≤
        500000*(inputLength a)^5 := by
  let L := inputLength a
  have hL : 2 + m ≤ L := Nat.le_add_right _ _
  have hL' : L ≤ L^4 := Nat.le_self_pow (by decide) _
  have hb : roundingBits a ≤ 10000*L^4 := roundingBits_le a
  have hp (p : SiteIndex m) : (preparedSample a p).ops ≤ 40*m := by
    rcases p with (_|_)|t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (sampleData_spec a (t.val+1)).2.2.2
  have hc : Fintype.card (SiteIndex m × Fin 4) ≤ 8*L := by
    simp only [SiteIndex,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  calc
    _ ≤ ∑ _ : SiteIndex m × Fin 4, 62500*L^4 := by
      refine Finset.sum_le_sum (fun ij _ => ?_)
      have h := hp ij.1
      omega
    _ ≤ (8*L)*(62500*L^4) := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc
    _ = 500000*L^5 := by ring

end Hinf

end

/-! ## Expansion -/
section


open Polynomial
open scoped ComplexConjugate Classical
namespace Hinf
noncomputable section

/-- Each entry stores a pair of coefficients, numerator first. Entries with
index greater than the current order are zero. -/
abbrev CoeffTable := ℕ → ℂ × ℂ

def prior (v : CoeffTable) : CoeffTable
  | 0 => (0,0)
  | k+1 => v k

/-- One cell of a layer. The list records one result per Gaussian integer
operation in evaluation order. The two outputs are shared with the list. -/
def expansionCell (D α β : ℂ) (v u : ℂ × ℂ) : (ℂ × ℂ) × List ℂ :=
  let m₁ := D * v.1
  let m₂ := α * u.1
  let m₃ := β * v.2
  let m₄ := D * v.2
  let m₅ := α * u.2
  let t := m₁ - m₂
  let p := t + m₃
  let q := m₄ - m₅
  ((p,q), [m₁,m₂,m₃,m₄,m₅,t,p,q])

/-- Gaussian integer with a simultaneous upper bound on both components. -/
def CellBound (R : ℝ) (z : ℂ) : Prop := GaussianInt z ∧ ‖z‖ ≤ R

/-- Each component takes at most n+1 magnitude bits and one sign bit.
The endpoint 2^n itself is allowed by the schedule. -/
theorem CellBound.bits {n : ℕ} {z : ℂ} (hz : CellBound (2^n) z) :
    ∃ x y : ℤ, z = (x:ℂ) + (y:ℂ)*Complex.I ∧
      x.natAbs.size ≤ n+1 ∧ y.natAbs.size ≤ n+1 := by
  obtain ⟨⟨x,y,he⟩,hn⟩ := hz
  have hbit (b : ℤ) (hb : |(b:ℝ)| ≤ (2:ℝ)^n) : b.natAbs.size ≤ n+1 := by
    have ht := hb.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self n))
    rw [← Int.cast_abs, ← Int.cast_natAbs] at ht
    apply Nat.size_le.mpr
    exact_mod_cast ht
  refine ⟨x,y,he,hbit x ?_,hbit y ?_⟩
  · simpa [he] using (Complex.abs_re_le_norm z).trans hn
  · simpa [he] using (Complex.abs_im_le_norm z).trans hn

private theorem cell_mul {R S : ℝ} {z w : ℂ} (hz : CellBound R z) (hw : CellBound S w) :
    CellBound (R*S) (z*w) :=
  ⟨hz.1.mul hw.1, by
    rw [norm_mul]
    exact mul_le_mul hz.2 hw.2 (norm_nonneg _) ((norm_nonneg _).trans hz.2)⟩

private theorem cell_sub {R S : ℝ} {z w : ℂ} (hz : CellBound R z) (hw : CellBound S w) :
    CellBound (R+S) (z-w) :=
  ⟨hz.1.sub hw.1, (norm_sub_le _ _).trans (add_le_add hz.2 hw.2)⟩

private theorem cell_add {R S : ℝ} {z w : ℂ} (hz : CellBound R z) (hw : CellBound S w) :
    CellBound (R+S) (z+w) :=
  ⟨hz.1.add hw.1, (norm_add_le _ _).trans (add_le_add hz.2 hw.2)⟩

private theorem cell_mono {R S : ℝ} {z : ℂ} (hz : CellBound R z) (h : R ≤ S) :
    CellBound S z := ⟨hz.1,hz.2.trans h⟩

private theorem cell_values {R S : ℝ} {D α β : ℂ} {v u : ℂ × ℂ}
    (hD : CellBound R D) (hα : CellBound R α) (hβ : CellBound R β)
    (hv : CellBound S v.1 ∧ CellBound S v.2) (hu : CellBound S u.1 ∧ CellBound S u.2) :
    let c := expansionCell D α β v u
    (∀ z ∈ c.2, CellBound (4*R*S) z) ∧
      CellBound (4*R*S) c.1.1 ∧ CellBound (4*R*S) c.1.2 := by
  have h : 0 ≤ R*S := mul_nonneg ((norm_nonneg _).trans hD.2) ((norm_nonneg _).trans hv.1.2)
  have h₁ : R*S ≤ 4*R*S := by linarith only [h]
  have h₂ : R*S+R*S ≤ 4*R*S := by linarith only [h]
  have h₃ : R*S+R*S+R*S ≤ 4*R*S := by linarith only [h]
  have a := cell_mul hD hv.1
  have b := cell_mul hα hu.1
  have c := cell_mul hβ hv.2
  have d := cell_mul hD hv.2
  have e := cell_mul hα hu.2
  have t := cell_sub a b
  have p := cell_mono (cell_add t c) h₃
  have q := cell_mono (cell_sub d e) h₂
  refine ⟨?_,p,q⟩
  simp only [expansionCell, List.mem_cons, List.not_mem_nil, or_false]
  rintro z (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact cell_mono a h₁
  · exact cell_mono b h₁
  · exact cell_mono c h₁
  · exact cell_mono d h₁
  · exact cell_mono e h₁
  · exact cell_mono t h₂
  · exact p
  · exact q

/-- Append one summand with numerator β and denominator D−αX to a
partial fraction. Each new coefficient reads two old entries. -/
def nextTable (D α β : ℂ) (v : CoeffTable) : CoeffTable :=
  fun j => (expansionCell D α β (v j) (prior v j)).1

def layerCost (n : ℕ) (D α β : ℂ) (v : CoeffTable) : ℕ :=
  ∑ j ∈ Finset.range (n+2), (expansionCell D α β (v j) (prior v j)).2.length

theorem layerCost_eq (n : ℕ) (D α β : ℂ) (v : CoeffTable) :
    layerCost n D α β v = 8*(n+2) := by
  simp [layerCost, expansionCell, Nat.mul_comm]

def initTable : CoeffTable := fun k => (0, if k = 0 then 1 else 0)

/-- A layer schedule stores the previous coefficient pairs. Each step
uses one new index and records a bound for every intermediate result. -/
inductive Expansion {ι : Type} (D α β : ι → ℂ) (B : ℕ) :
    Finset ι → CoeffTable → ℕ → Prop where
  | start : Expansion D α β B ∅ initTable 0
  | step {s : Finset ι} {v : CoeffTable} {t : ℕ} (i : ι) (hi : i ∉ s)
      (prev : Expansion D α β B s v t)
      (hD : CellBound (2^(B+1)) (D i)) (hα : CellBound (2^(B+1)) (α i))
      (hβ : CellBound (2^(B+1)) (β i))
      (htrace : ∀ j, ∀ z ∈ (expansionCell (D i) (α i) (β i) (v j) (prior v j)).2,
        CellBound (2^((B+3)*(s.card+1))) z) :
      Expansion D α β B (insert i s) (nextTable (D i) (α i) (β i) v)
        (t + layerCost s.card (D i) (α i) (β i) v)

theorem expansion_cost {ι : Type} {D α β : ι → ℂ} {B : ℕ} {s : Finset ι}
    {v : CoeffTable} {t : ℕ} (h : Expansion D α β B s v t) :
    t = 4 * s.card * (s.card + 3) := by
  induction h with
  | start => simp
  | step i hi _ _ _ _ _ ih =>
    rw [ih, layerCost_eq, Finset.card_insert_of_notMem hi]
    ring

theorem expansion_tail {ι : Type} {D α β : ι → ℂ} {B : ℕ} {s : Finset ι}
    {v : CoeffTable} {t : ℕ} (h : Expansion D α β B s v t) :
    ∀ j, s.card < j → v j = (0,0) := by
  induction h with
  | start =>
    intro j hj
    simp [initTable, (show j ≠ 0 by omega)]
  | @step s v t i hi _ _ _ _ _ ih =>
    intro j hj
    rw [Finset.card_insert_of_notMem hi] at hj
    cases j with
    | zero => omega
    | succ k =>
      simp [nextTable, expansionCell, prior, ih (k+1) (by omega), ih k (by omega)]

private theorem cell_layer {B n : ℕ} {D α β : ℂ} {v : CoeffTable}
    (hD : CellBound (2^(B+1)) D) (hα : CellBound (2^(B+1)) α)
    (hβ : CellBound (2^(B+1)) β)
    (hv : ∀ j, CellBound (2^((B+3)*n)) (v j).1 ∧ CellBound (2^((B+3)*n)) (v j).2) :
    (∀ j, ∀ z ∈ (expansionCell D α β (v j) (prior v j)).2,
        CellBound (2^((B+3)*(n+1))) z) ∧
    ∀ j, CellBound (2^((B+3)*(n+1))) (nextTable D α β v j).1 ∧
      CellBound (2^((B+3)*(n+1))) (nextTable D α β v j).2 := by
  have hu (j : ℕ) : CellBound (2^((B+3)*n)) (prior v j).1 ∧
      CellBound (2^((B+3)*n)) (prior v j).2 := by
    cases j with
    | zero =>
      have hz : CellBound (2^((B+3)*n)) 0 := ⟨⟨0,0,by simp⟩, by rw [norm_zero]; positivity⟩
      exact ⟨hz,hz⟩
    | succ k => exact hv k
  have hx : 4*(2:ℝ)^(B+1)*2^((B+3)*n) = 2^((B+3)*(n+1)) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [← hx]
  exact ⟨fun j => (cell_values hD hα hβ (hv j) (hu j)).1,
    fun j => (cell_values hD hα hβ (hv j) (hu j)).2⟩


def clearedTable (W : ℂ) (P Q : ℂ[X]) : CoeffTable :=
  fun k => (W*P.coeff k, W*Q.coeff k)

theorem cleared_step (W D c t : ℂ) (P Q : ℂ[X]) :
    clearedTable (D*W) (C t * Q + (1 - C c * X) * P) ((1 - C c * X) * Q) =
      nextTable D (D*c) (D*t) (clearedTable W P Q) := by
  funext k
  cases k <;> apply Prod.ext <;>
    simp only [clearedTable, nextTable, expansionCell, prior, sub_mul, one_mul, 
      mul_assoc (C c), coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul] <;> ring

def partialTop {ι : Type} (c t : ι → ℂ) (s : Finset ι) : ℂ[X] :=
  ∑ i ∈ s, C (t i) * ∏ j ∈ s.erase i, (1 - C (c j) * X)

theorem partial_insert {ι : Type} (c t : ι → ℂ) (s : Finset ι) (i : ι)
    (hi : i ∉ s) :
    partialTop c t (insert i s) = C (t i) * (∏ j ∈ s, (1 - C (c j) * X)) +
      (1 - C (c i) * X) * partialTop c t s := by
  unfold partialTop
  rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
  apply congrArg (fun z => C (t i) * (∏ j ∈ s, (1 - C (c j) * X)) + z)
  apply Finset.sum_congr rfl
  intro j hj
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  have hnot : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot, mul_left_comm]

private theorem expansion_exists {ι : Type} (D c t : ι → ℂ) {B : ℕ}
    (hD : ∀ i, CellBound (2^(B+1)) (D i))
    (hα : ∀ i, CellBound (2^(B+1)) (D i*c i))
    (hβ : ∀ i, CellBound (2^(B+1)) (D i*t i)) (s : Finset ι) :
    let v := clearedTable (∏ i ∈ s, D i) (partialTop c t s) (∏ i ∈ s, (1 - C (c i) * X))
    (∃ cost, Expansion D (fun i => D i*c i) (fun i => D i*t i) B s v cost) ∧
    ∀ j, CellBound (2^((B+3)*s.card)) (v j).1 ∧ CellBound (2^((B+3)*s.card)) (v j).2 := by
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    have htable : clearedTable 1 0 1 = initTable := by funext j; simp [clearedTable,initTable,coeff_one]
    rw [Finset.prod_empty, Finset.prod_empty, show partialTop c t ∅ = 0 by simp [partialTop], htable]
    refine ⟨⟨0,.start⟩,?_⟩
    have hz : CellBound 1 0 := ⟨⟨0,0,by simp⟩,by simp⟩
    have ho : CellBound 1 1 := ⟨GaussianInt.one,norm_one.le⟩
    intro j
    simp only [Finset.card_empty, mul_zero, pow_zero, initTable]
    split <;> exact ⟨hz,by assumption⟩
  | @insert i s hi ih =>
    obtain ⟨⟨cost,hcost⟩,hrow⟩ := ih
    have hstep := cell_layer (B := B) (n := s.card) (hD i) (hα i) (hβ i) hrow
    rw [Finset.prod_insert hi, Finset.prod_insert hi, partial_insert _ _ _ _ hi, cleared_step,
      Finset.card_insert_of_notMem hi]
    exact ⟨⟨_,.step i hi hcost (hD i) (hα i) (hβ i) hstep.1⟩,hstep.2⟩

/-- An arithmetic schedule expanding the scaled numerator and denominator.
All arithmetic is on Gaussian integers. Each layer increases the certified
bit bound by B+3, and the complete table uses 4N(N+3) ring operations. -/
theorem expand_peak {ι : Type} [Fintype ι] (w d : ι → ℂ) (D : ι → ℕ)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hw : ∀ i, ‖w i‖ = 1) (hd : ∀ i, ‖d i‖ ≤ 2)
    (hnum : ∀ i, GaussianInt ((D i : ℂ) * ((ε^12:ℝ):ℂ) * d i))
    (hden : ∀ i, GaussianInt ((D i : ℂ) * (1-((ε^12:ℝ):ℂ)) * conj (w i)))
    {B : ℕ} (hB : ∀ i, D i ≤ 2^B) :
    Expansion (fun i => (D i:ℂ))
      (fun i => (D i:ℂ) * ((1-((ε^12:ℝ):ℂ)) * conj (w i)))
      (fun i => (D i:ℂ) * (d i * ((ε^12:ℝ):ℂ))) B Finset.univ
      (clearedTable (∏ i, (D i:ℂ)) (peakNum ε d w) (peakDen ε w))
      (4 * Fintype.card ι * (Fintype.card ι + 3)) := by
  let D' := fun i => (D i : ℂ)
  let c := fun i => (1-((ε^12:ℝ):ℂ)) * conj (w i)
  let t := fun i => d i * ((ε^12:ℝ):ℂ)
  have hε : ε^12 ≤ 1 := pow_le_one₀ he.le he1
  have hD' (i : ι) : ‖D' i‖ ≤ (2:ℝ)^B := by
    unfold D'
    rw [Complex.norm_natCast]
    exact_mod_cast hB i
  have hD (i : ι) : CellBound (2^(B+1)) (D' i) :=
    ⟨GaussianInt.ofNat _, (hD' i).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  have hα (i : ι) : CellBound (2^(B+1)) (D' i*c i) := by
    have hc : ‖c i‖ ≤ 1 := by
      unfold c
      rw [norm_mul, Complex.norm_conj, hw, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hε)]
      exact sub_le_self _ (by positivity)
    refine ⟨?_,?_⟩
    · unfold c
      rw [← mul_assoc]
      exact hden i
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (hD i).2
  have hβ (i : ι) : CellBound (2^(B+1)) (D' i*t i) := by
    refine ⟨?_,?_⟩
    · unfold t
      rw [mul_comm (d i), ← mul_assoc]
      exact hnum i
    · unfold t
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (pow_nonneg he.le _), pow_succ (2:ℝ) B]
      exact mul_le_mul (hD' i) ((mul_le_of_le_one_right (norm_nonneg _) hε).trans (hd i))
        (by positivity) (by positivity)
  obtain ⟨cost,hs⟩ := (expansion_exists D' c t hD hα hβ Finset.univ).1
  have hc := expansion_cost hs
  rw [Finset.card_univ] at hc
  rw [← hc]
  exact hs

end
end Hinf

end

/-! ## ExpandInt -/
section


namespace Hinf.IntExpansion
open scoped Classical

/-- Gaussian integer registers, a numerator-denominator pair, and the three
cleared constants D, α, β used to add the fraction β / (D − αX). -/
abbrev Reg := ℤ × ℤ
abbrev Entry := Reg × Reg
abbrev Term := Reg × Reg × Reg

def zeroEntry : Entry := ((0,0),(0,0))
def oneEntry : Entry := ((0,0),(1,0))

/-- Every integer arithmetic operation contributes its result to the trace. -/
def times (x y : Reg) : Reg × List ℤ :=
  let a := x.1 * y.1
  let b := x.2 * y.2
  let c := x.1 * y.2
  let d := x.2 * y.1
  let r := a-b
  let i := c+d
  ((r,i),[a,b,c,d,r,i])

def plus (x y : Reg) : Reg × List ℤ :=
  let r := x.1 + y.1
  let i := x.2 + y.2
  ((r,i),[r,i])

def minus (x y : Reg) : Reg × List ℤ :=
  let r := x.1 - y.1
  let i := x.2 - y.2
  ((r,i),[r,i])

def cell (τ : Term) (v u : Entry) : Entry × List ℤ :=
  let a := times τ.1 v.1
  let b := times τ.2.1 u.1
  let c := times τ.2.2 v.2
  let d := times τ.1 v.2
  let e := times τ.2.1 u.2
  let t := minus a.1 b.1
  let p := plus t.1 c.1
  let q := minus d.1 e.1
  ((p.1,q.1),a.2 ++ b.2 ++ c.2 ++ d.2 ++ e.2 ++ t.2 ++ p.2 ++ q.2)

theorem cell_cost (τ : Term) (x y : Entry) : (cell τ x y).2.length = 36 := rfl

/-- Scan the old table once, retaining the preceding entry and padding
the two ends by zero. -/
def layer (τ : Term) (prev : Entry) : List Entry → List (Entry × List ℤ)
  | [] => [cell τ zeroEntry prev]
  | x :: xs => cell τ x prev :: layer τ x xs

def traceCost (xs : List (Entry × List ℤ)) : ℕ := (xs.map (fun x => x.2.length)).sum

/-- The executable integer algorithm. Its second output counts the signed
integer additions, subtractions and multiplications in all layers. -/
def run : List Term → List Entry × ℕ
  | [] => ([oneEntry],0)
  | τ :: ts =>
    let old := run ts
    let out := layer τ zeroEntry old.1
    (out.map Prod.fst, old.2 + traceCost out)

private theorem layer_cost (τ : Term) (prev : Entry) (xs : List Entry) :
    (layer τ prev xs).length = xs.length + 1 ∧
    traceCost (layer τ prev xs) = 36*(xs.length + 1) := by
  induction xs generalizing prev with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hlen,hcost⟩ := ih x
    constructor
    · rw [layer,List.length_cons,List.length_cons,hlen]
    · change (cell τ x prev).2.length + traceCost (layer τ x xs) = _
      rw [cell_cost,hcost,List.length_cons]
      ring

theorem run_cost (ts : List Term) :
    (run ts).1.length = ts.length+1 ∧ (run ts).2 = 18*ts.length*(ts.length+3) := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons τ ts ih =>
    obtain ⟨hlen,hcost⟩ := layer_cost τ zeroEntry (run ts).1
    constructor
    · simp only [run,List.length_cons,List.length_map,hlen,ih.1]
    · simp only [run,List.length_cons,hcost,ih.1,ih.2]
      ring

noncomputable def value (x : Reg) : ℂ := (x.1:ℂ) + (x.2:ℂ)*Complex.I
noncomputable def pair (x : Entry) : ℂ × ℂ := (value x.1, value x.2)
def read (xs : List Entry) (j : ℕ) : Entry := xs[j]?.getD zeroEntry
noncomputable def decode (xs : List Entry) : CoeffTable := fun j => pair (read xs j)

private theorem times_eq (x y : Reg) : value (times x y).1 = value x * value y := by
  apply Complex.ext <;> simp [value,times,Complex.mul_re,Complex.mul_im]

private theorem plus_eq (x y : Reg) : value (plus x y).1 = value x + value y := by
  simp [plus,value]
  ring

private theorem minus_eq (x y : Reg) : value (minus x y).1 = value x - value y := by
  simp [minus,value]
  ring

private theorem cell_eq (τ : Term) (v u : Entry) :
    pair (cell τ v u).1 =
      (expansionCell (value τ.1) (value τ.2.1) (value τ.2.2) (pair v) (pair u)).1 := by
  simp only [pair,cell,expansionCell,plus_eq,minus_eq,times_eq]

private theorem layer_read (τ : Term) (prev : Entry) (xs : List Entry) (j : ℕ) :
    read ((layer τ prev xs).map Prod.fst) j =
      (cell τ (read xs j) (read (prev :: xs) j)).1 := by
  induction xs generalizing prev j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j =>
      simp [layer,read,cell,times,plus,minus,zeroEntry]
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih x j

theorem decode_layer (τ : Term) (xs : List Entry) :
    decode ((layer τ zeroEntry xs).map Prod.fst) =
      nextTable (value τ.1) (value τ.2.1) (value τ.2.2) (decode xs) := by
  funext j
  have hp : pair (read (zeroEntry :: xs) j) = prior (decode xs) j := by
    cases j with
    | zero => simp [read,pair,zeroEntry,value,prior]
    | succ j => rfl
  unfold decode at *
  rw [layer_read,cell_eq,hp]
  rfl

theorem decode_start : decode [oneEntry] = initTable := by
  funext j
  cases j <;> simp [decode,read,pair,oneEntry,zeroEntry,value,initTable]

/-- This simulation theorem also identifies the order of terms used in a
schedule. Every index is visited exactly once. -/
theorem run_spec {ι : Type} {D α β : ι → ℂ} {B : ℕ} {s : Finset ι}
    {v : CoeffTable} {t : ℕ} (h : Expansion D α β B s v t)
    (f : ι → Term) (hd : ∀ i, value (f i).1 = D i)
    (ha : ∀ i, value (f i).2.1 = α i) (hb : ∀ i, value (f i).2.2 = β i) :
    ∃ is : List ι, is.Nodup ∧ is.toFinset = s ∧ decode (run (is.map f)).1 = v := by
  induction h with
  | start => exact ⟨[],by simp,by simp,decode_start⟩
  | @step s v t i hi _ _ _ _ _ ih =>
    obtain ⟨is,hn,hs,hv⟩ := ih
    have hnot : i ∉ is := fun hmem => hi (hs ▸ List.mem_toFinset.mpr hmem)
    refine ⟨i :: is,List.nodup_cons.mpr ⟨hnot,hn⟩,?_,?_⟩
    · rw [List.toFinset_cons,hs]
    · simp only [List.map_cons,run,decode_layer,hd,ha,hb,hv]

private theorem constants {ι : Type} {D α β : ι → ℂ} {B : ℕ} {s : Finset ι}
    {v : CoeffTable} {t : ℕ} (h : Expansion D α β B s v t) :
    ∀ i ∈ s, ∃ τ : Term, value τ.1 = D i ∧ value τ.2.1 = α i ∧ value τ.2.2 = β i := by
  induction h with
  | start => simp
  | step i _ _ hd ha hb _ ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · obtain ⟨x,y,hD⟩ := hd.1
      obtain ⟨a,b,hA⟩ := ha.1
      obtain ⟨c,d,hB⟩ := hb.1
      exact ⟨((x,y),(a,b),(c,d)),hD.symm,hA.symm,hB.symm⟩
    · exact ih j hj

/-- Every full Gaussian expansion has an integer realization using one
triple for each input and exactly 18 N (N + 3) integer operations. -/
theorem realize {ι : Type} [Fintype ι] {D α β : ι → ℂ} {B : ℕ}
    {v : CoeffTable} {t : ℕ} (h : Expansion D α β B Finset.univ v t) :
    ∃ (f : ι → Term) (is : List ι), is.Nodup ∧ is.toFinset = Finset.univ ∧
      (∀ i, value (f i).1 = D i ∧ value (f i).2.1 = α i ∧ value (f i).2.2 = β i) ∧
      decode (run (is.map f)).1 = v ∧
      (run (is.map f)).2 = 18 * Fintype.card ι * (Fintype.card ι + 3) := by
  choose f hD hA hB using (fun i => constants h i (Finset.mem_univ i))
  obtain ⟨is,hn,hs,hv⟩ := run_spec h f hD hA hB
  refine ⟨f,is,hn,hs,fun i => ⟨hD i,hA i,hB i⟩,hv,?_⟩
  have hl : is.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup hn,hs,Finset.card_univ]
  rw [(run_cost _).2,List.length_map,hl]

end Hinf.IntExpansion

end

/-! ## Terms -/
section



open scoped ComplexConjugate
namespace Hinf

/-- Executable indexing of the paired terms of the target. -/
abbrev TermIndex (m : ℕ) := (SiteIndex m × Fin 4) × Bool

noncomputable def termAt {m : ℕ} (i : TermIndex m) :
    (↥(sampleSites m) × Fin 4) × Bool := ((sampleAt i.1.1, i.1.2), i.2)

theorem termAt_bijective (m : ℕ) : Function.Bijective (@termAt m) := by
  let e := Equiv.ofBijective (@sampleAt m) (sampleAt_bijective m)
  exact ((e.prodCongr (Equiv.refl (Fin 4))).prodCongr (Equiv.refl Bool)).bijective

open IntExpansion

private def regMul (x y : Reg) : Reg := (times x y).1
private def regConj (x : Reg) : Reg := (x.1, -x.2)
private def regMirror (x : Reg) (b : Bool) : Reg := if b then regConj x else x
private def regScale (s : ℤ) (x : Reg) : Reg := (s*x.1, s*x.2)

private theorem regMul_spec (x y : Reg) : value (regMul x y) = value x * value y := by
  apply Complex.ext <;> simp [regMul,value,times,Complex.mul_re,Complex.mul_im]

private theorem regConj_spec (x : Reg) : value (regConj x) = conj (value x) := by
  simp [regConj,value]

private theorem regScale_spec (s : ℤ) (x : Reg) : value (regScale s x) = (s:ℂ)*value x := by
  simp [regScale,value,mul_add,mul_assoc]

private theorem regMirror_spec {ι : Type} (v : ι → ℂ) (i : ι) (b : Bool) (n : ℕ)
    (x : Reg) (h : value x = (n:ℂ)*v i) :
    value (regMirror x b) = (n:ℂ)*mirror v (i,b) := by
  cases b <;> simp [regMirror,regConj_spec,h,mirror]

/-- The cleared coordinates of the Cayley point at parameter j/r. -/
private def pointReg (r j : ℕ) : ℕ × Reg :=
  (r^2+j^2, regMul (r,j) (r,j))

private theorem pointReg_spec (r j : ℕ) (hr : 0 < r) :
    value (pointReg r j).2 = ((pointReg r j).1:ℂ)*cayley ((j:ℝ)/r) := by
  have he : ((r^2+j^2:ℕ):ℂ) * cayley ((j:ℝ)/r) = ((r:ℂ)+(j:ℂ)*Complex.I)^2 := by
    rw [cayley, ← mul_div_assoc, div_eq_iff (cayley_den _)]
    push_cast
    have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  dsimp only [pointReg]
  rw [he,regMul_spec,pow_two]
  simp [value]

private def siteReg {m : ℕ} : SiteIndex m → ℕ × Reg
  | .inl false => (1,(1,0))
  | .inl true => (1,(-1,0))
  | .inr t => pointReg 1 (t.val+1)

private theorem siteReg_spec {m : ℕ} (p : SiteIndex m) :
    1 ≤ (siteReg p).1 ∧ (siteReg p).1 ≤ 2^(2*(m+2)) ∧
      value (siteReg p).2 = ((siteReg p).1:ℂ) * (sampleAt p).val := by
  have h : (1:ℕ) ≤ 2^(2*(m+2)) := one_le_pow₀ (by decide)
  rcases p with (_|_)|t
  · exact ⟨le_rfl,h,by simp [siteReg,value,sampleAt,sitePoint]⟩
  · exact ⟨le_rfl,h,by simp [siteReg,value,sampleAt,sitePoint]⟩
  · refine ⟨Nat.le_add_right _ _,?_,?_⟩
    · have hmi : t.val+2 ≤ 2^(m+2) := by
        rw [pow_add]
        have hpow := Nat.lt_two_pow_self (n := m)
        omega
      rw [mul_comm 2 (m+2), pow_mul]
      exact le_trans (by nlinarith : 1+(t.val+1)^2 ≤ (t.val+2)^2) (Nat.pow_le_pow_left hmi 2)
    · simpa only [sampleAt,sitePoint,siteReg,Nat.cast_add,Nat.cast_one,div_one] using
        pointReg_spec 1 (t.val+1) (by decide)

private def rotationReg (k : ℕ) (j : Fin 4) : ℕ × Reg := pointReg (2^(5*k)) (j.val+1)

private theorem rotationReg_spec (k : ℕ) (j : Fin 4) :
    1 ≤ (rotationReg k j).1 ∧ (rotationReg k j).1 ≤ 2^(10*k+5) ∧
      value (rotationReg k j).2 = ((rotationReg k j).1:ℂ) *
        cayley (((j.val:ℝ)+1)*(dyadic k : ℝ)^5) := by
  let r : ℕ := 2^(5*k)
  have hr : 0 < r := by unfold r; positivity
  have hrs : 1 ≤ r^2 := one_le_pow₀ hr
  refine ⟨le_trans hrs (Nat.le_add_right _ _), ?_, ?_⟩
  · change r^2+(j.val+1)^2 ≤ 2^(10*k+5)
    have hjs : (j.val+1)^2 ≤ 16 := Nat.pow_le_pow_left j.isLt 2
    have h : 2^(10*k+5) = r^2 * 32 := by
      unfold r
      rw [pow_add, ← pow_mul, show 10*k = 5*k*2 by omega, show (2:ℕ)^5 = 32 by decide]
    rw [h]
    omega
  · have he : ((j.val:ℝ)+1)*(dyadic k : ℝ)^5 = ((j.val+1:ℕ):ℝ)/r := by
      unfold dyadic r
      push_cast
      rw [← pow_mul, div_pow, one_pow, mul_one_div, mul_comm k 5]
    rw [he]
    exact pointReg_spec r _ hr

private def centerReg {m : ℕ} (k : ℕ) (p : SiteIndex m) (j : Fin 4) : ℕ × Reg :=
  let x := siteReg p
  let y := rotationReg k j
  (x.1*y.1,regMul x.2 y.2)

private theorem centerReg_spec {m : ℕ} (k : ℕ) (p : SiteIndex m) (j : Fin 4) :
    1 ≤ (centerReg k p j).1 ∧ (centerReg k p j).1 ≤ 2^(2*(m+2)+(10*k+5)) ∧
      value (centerReg k p j).2 = ((centerReg k p j).1:ℂ) *
        centers (sampleSites m) (dyadic k) (sampleAt p,j) := by
  obtain ⟨hn,hn',he⟩ := siteReg_spec p
  obtain ⟨ht,ht',he'⟩ := rotationReg_spec k j
  refine ⟨one_le_mul_of_one_le_of_one_le hn ht,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul hn' ht'
  · dsimp only [centerReg,centers]
    rw [regMul_spec,he,he',Nat.cast_mul,mul_mul_mul_comm]

/-- The extra powers of two clear the twelfth power of the dyadic width
and the grid denominator of the weight. -/
private def kernelDen (c k : ℕ) : ℕ := c * 2^(12*k) * 2^(4*k+2)

private def kernelRegisters (c k : ℕ) (v u : Reg) : Term :=
  ((kernelDen c k,0),
    regScale (((2:ℤ)^(12*k)-1)*2^(4*k+2)) (regConj v),
    regScale c u)

private theorem kernelRegisters_spec {c k : ℕ} {v u : Reg} {w d : ℂ}
    (hv : value v = (c:ℂ)*w) (hu : value u = (2:ℂ)^(4*k+2)*d) :
    let ε := (dyadic k : ℝ)
    let D := kernelDen c k
    let τ := kernelRegisters c k v u
    value τ.1 = (D:ℂ) ∧
    value τ.2.1 = (D:ℂ) * ((1-((ε^12:ℝ):ℂ)) * conj w) ∧
    value τ.2.2 = (D:ℂ) * (d * ((ε^12:ℝ):ℂ)) := by
  have hdye : (((dyadic k : ℝ)^12 : ℝ):ℂ) = 1 / (2:ℂ)^(12*k) := by
    unfold dyadic
    push_cast
    rw [← pow_mul, div_pow, one_pow, mul_comm k 12]
  have hcancel : (2:ℂ)^(12*k)*(1/2^(12*k)) = 1 :=
    mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))
  have hsub : (2:ℂ)^(12*k)*(1-1/2^(12*k)) = (2:ℂ)^(12*k)-1 := by
    rw [mul_sub, mul_one, hcancel]
  dsimp only [kernelRegisters]
  refine ⟨by simp [value],?_,?_⟩
  · rw [regScale_spec,regConj_spec,hv,map_mul,map_natCast,hdye,kernelDen]
    push_cast
    rw [← hsub]
    ring
  · rw [regScale_spec,hu,hdye,kernelDen]
    push_cast
    symm
    calc
      _ = ((2:ℂ)^(12*k)*(1/2^(12*k))) * ((c:ℂ)*(2^(4*k+2)*d)) := by ring
      _ = _ := by rw [hcancel, one_mul]

def termDen {m : ℕ} (a : Fin m → ℕ) (i : TermIndex m) : ℕ :=
  kernelDen (centerReg (precision a) i.1.1 i.1.2).1 (precision a)

/-- Integer registers for the constant, linear coefficient and numerator
of the term corresponding to an indexed site, test, and conjugation flag. -/
def termsFor {m : ℕ} (a : Fin m → ℕ) (i : TermIndex m) : Term :=
  let k := precision a
  let v := centerReg k i.1.1 i.1.2
  let u := weightNumerators a i.1.1 i.1.2
  kernelRegisters v.1 k (regMirror v.2 i.2) (regMirror u i.2)

theorem termsFor_spec {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) (i : TermIndex m) :
    let ε := (dyadic (precision a) : ℝ)
    let w := mirror (centers (sampleSites m) ε)
    let d := mirror (roundedWeights (fun j => (a j:ℝ)) (precision a))
    let D := termDen a i
    let τ := termsFor a i
    (1 ≤ D ∧ D ≤ 2^(40*(precision a+m+2))) ∧
    value τ.1 = (D:ℂ) ∧
    value τ.2.1 = (D:ℂ) * ((1-((ε^12:ℝ):ℂ)) * conj (w (termAt i))) ∧
    value τ.2.2 = (D:ℂ) * (d (termAt i) * ((ε^12:ℝ):ℂ)) := by
  rcases i with ⟨⟨p,j⟩,b⟩
  let k := precision a
  let v := centerReg k p j
  let u := weightNumerators a p j
  let d := roundedWeights (fun t => (a t:ℝ)) k
  obtain ⟨hc,hc',hv⟩ := centerReg_spec k p j
  have hu : value u = ((2^(4*k+2):ℕ):ℂ)*d (sampleAt p,j) := by
    have hd : d (sampleAt p,j) = value u / (2:ℂ)^(4*k+2) :=
      (rounded_weights_eval a ha p j).2.2.2
    rw [hd,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  have hu' : value (regMirror u b) =
      (2:ℂ)^(4*k+2)*mirror d ((sampleAt p,j),b) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      regMirror_spec d (sampleAt p,j) b (2^(4*k+2)) u hu
  constructor
  · change 1 ≤ kernelDen v.1 k ∧ kernelDen v.1 k ≤ 2^(40*(k+m+2))
    unfold kernelDen
    constructor
    · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)))
        (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
    · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc'))
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)
  · exact kernelRegisters_spec (k := k)
      (regMirror_spec (centers (sampleSites m) (dyadic k)) (sampleAt p,j) b v.1 v.2 hv) hu'

end Hinf

end

/-! ## Assembly -/
section





open Polynomial
open scoped ComplexConjugate Classical

namespace Hinf
open IntExpansion

/-- Enumerate both endpoints and all integer Cayley parameters. At each
site visit four directions, each accompanied by its complex conjugate. -/
def termOrder (m : ℕ) : List (TermIndex m) :=
  let sites : List (SiteIndex m) :=
    .inl false :: .inl true :: (List.finRange (2*m+1)).map Sum.inr
  (sites ×ˢ List.finRange 4) ×ˢ [false,true]

theorem termOrder_length (m : ℕ) : (termOrder m).length = 16*m+24 := by
  simp only [termOrder,List.length_product,List.length_cons,List.length_map,
    List.length_finRange,List.length_nil]
  ring

theorem termOrder_mem {m : ℕ} (i : TermIndex m) : i ∈ termOrder m := by
  obtain ⟨⟨p,j⟩,b⟩ := i
  refine List.mem_product.mpr ⟨List.mem_product.mpr ⟨?_,List.mem_finRange j⟩,?_⟩
  · rcases p with (_|_)|t
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩))
  · cases b <;> simp

/-- Actual signed integer output, including the count of integer operations
performed by the coefficient expansion after the constants are prepared. -/
def assemble {m : ℕ} (a : Fin m → ℕ) : List Entry × ℕ :=
  run ((termOrder m).map (termsFor a))

theorem assemble_cost {m : ℕ} (a : Fin m → ℕ) :
    (assemble a).1.length = (16*m+24)+1 ∧
    (assemble a).2 = 18*(16*m+24)*((16*m+24)+3) := by
  simpa only [assemble,List.length_map,termOrder_length] using
    run_cost ((termOrder m).map (termsFor a))

private theorem run_partial {ι : Type} (D c t : ι → ℂ) (f : ι → Term)
    (hd : ∀ i, value (f i).1 = D i)
    (ha : ∀ i, value (f i).2.1 = D i*c i)
    (hb : ∀ i, value (f i).2.2 = D i*t i) (xs : List ι) (hn : xs.Nodup) :
    decode (run (xs.map f)).1 =
      clearedTable (∏ i ∈ xs.toFinset, D i) (partialTop c t xs.toFinset)
        (∏ i ∈ xs.toFinset, (1 - C (c i) * X)) := by
  induction xs with
  | nil =>
    have htable : clearedTable 1 0 1 = initTable := by
      funext j
      simp [clearedTable,initTable,coeff_one]
    simp only [List.map_nil,run,decode_start,List.toFinset_nil,Finset.prod_empty,
      show partialTop c t ∅ = 0 by simp [partialTop],htable]
  | cons i xs ih =>
    obtain ⟨hi,hn'⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ xs.toFinset := by simpa only [List.mem_toFinset] using hi
    rw [List.toFinset_cons,Finset.prod_insert hi',Finset.prod_insert hi',
      partial_insert _ _ _ _ hi',cleared_step]
    simp only [List.map_cons,run,decode_layer,hd,ha,hb,ih hn']

/-- The prescribed list order, as well as every other enumeration of the
same indices, computes the cleared product and partial fraction sum. -/
private theorem run_full {ι : Type} [Fintype ι] (ε : ℝ) (w d : ι → ℂ)
    (D : ι → ℕ) (f : ι → Term) (hd : ∀ i, value (f i).1 = (D i:ℂ))
    (ha : ∀ i, value (f i).2.1 = (D i:ℂ)*((1-((ε^12:ℝ):ℂ))*conj (w i)))
    (hb : ∀ i, value (f i).2.2 = (D i:ℂ)*(d i*((ε^12:ℝ):ℂ)))
    (xs : List ι) (hlen : xs.length = Fintype.card ι) (hall : ∀ i, i ∈ xs) :
    decode (run (xs.map f)).1 =
      clearedTable ((∏ i, D i : ℕ):ℂ) (peakNum ε d w) (peakDen ε w) := by
  have hset : xs.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall i)
  have hn : xs.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (xs : Multiset ι))).mp
    change xs.toFinset.card = xs.length
    rw [hset,Finset.card_univ,hlen]
  rw [Nat.cast_prod,run_partial (fun i => (D i:ℂ))
    (fun i => (1-((ε^12:ℝ):ℂ))*conj (w i)) (fun i => d i*((ε^12:ℝ):ℂ))
    f hd ha hb xs hn,hset]
  rfl

/-- The integer algorithm computes both target polynomials coefficient by
coefficient. Their common positive integer multiplier has polynomial bit
length and cancels in the quotient. -/
theorem assemble_correct {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∃ W : ℕ, 0 < W ∧ W ≤ 2^(2000000*(inputLength a)^5) ∧
      decode (assemble a).1 = clearedTable (W:ℂ) (numerator a) (denominator a) := by
  let ι := (↥(sampleSites m) × Fin 4) × Bool
  let e : TermIndex m ≃ ι := Equiv.ofBijective termAt (termAt_bijective m)
  let ε := (dyadic (precision a) : ℝ)
  let w := mirror (centers (sampleSites m) ε)
  let d := mirror (roundedWeights (fun j => (a j:ℝ)) (precision a))
  let D : ι → ℕ := fun i => termDen a (e.symm i)
  let f : ι → Term := fun i => termsFor a (e.symm i)
  let B := 40*(precision a+m+2)
  have spec (i : ι) :
      (1 ≤ D i ∧ D i ≤ 2^B) ∧ value (f i).1 = (D i:ℂ) ∧
      value (f i).2.1 = (D i:ℂ)*((1-((ε^12:ℝ):ℂ))*conj (w i)) ∧
      value (f i).2.2 = (D i:ℂ)*(d i*((ε^12:ℝ):ℂ)) := by
    have h := termsFor_spec a ha (e.symm i)
    have he : termAt (e.symm i) = i := e.apply_symm_apply i
    dsimp only at h
    rw [he] at h
    exact h
  have hc : Fintype.card ι = 16*m+24 := (construction_properties hm a ha).2.2.2.2.2.2
  have hpos : 0 < ∏ i, D i := Finset.prod_pos fun i _ => (spec i).1.1
  refine ⟨∏ i, D i,hpos,?_,?_⟩
  · calc
      _ ≤ ∏ _i : ι, 2^B := Finset.prod_le_prod' (fun i _ => (spec i).1.2)
      _ = 2^(B*(16*m+24)) := by rw [Finset.prod_const,Finset.card_univ,hc,← pow_mul]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.le_add_right _ _).trans (encoding_dimensions a)
  · have hlen : ((termOrder m).map e).length = Fintype.card ι := by
      rw [List.length_map,termOrder_length,hc]
    have hall (i : ι) : i ∈ (termOrder m).map e :=
      List.mem_map.mpr ⟨e.symm i,termOrder_mem _,e.apply_symm_apply i⟩
    have h := run_full ε w d D f (fun i => (spec i).2.1)
      (fun i => (spec i).2.2.1) (fun i => (spec i).2.2.2) _ hlen hall
    have hmap : f ∘ e = termsFor a := by
      funext i
      simp only [Function.comp_apply,f,Equiv.symm_apply_apply]
    rw [List.map_map,hmap] at h
    exact h

end Hinf

end
