import HinfTransfer

open Hinf
#check Hinf.verified_reduction
#print axioms Hinf.verified_reduction
#check Hinf.full_reduction
#check Hinf.read_approximate_value
#check Hinf.equal_degree
#print axioms Hinf.finite_gap
#print axioms Hinf.exact_reduction
#print axioms Hinf.output_bits
#print axioms Hinf.full_reduction
#print axioms Hinf.read_approximate_value
#print axioms Hinf.equal_degree
#check Hinf.value_transfer
#check Hinf.decision_transfer
#print axioms Hinf.sampleData_trace
#print axioms Hinf.rounded_weights_eval
#print axioms Hinf.sample_and_bisection_count
#print axioms Hinf.assemble_correct
#print axioms Hinf.assemble_cost
#print axioms Hinf.emit_correct
#print axioms Hinf.emit_size
#print axioms Hinf.valueBits_le
#print axioms Hinf.value_transfer
#print axioms Hinf.decision_transfer

/-- Equal inputs can be split by taking the first index. -/
example : Fits 2 (interpret (emit (fun _ : Fin 2 => 2))) := by
  obtain ⟨_,_,_,_,_,_,_,hf,_,_⟩ :=
    verified_reduction (m := 2) (by decide) (fun _ => 2) (fun _ => by norm_num)
  apply hf.mp
  refine ⟨{0}, ?_⟩
  simp [Finset.prod_const, Finset.card_compl]

/-- A single 2 cannot be split. This checks the conclusion for both orders. -/
example (e : Bool) : 1 ≤ optimum 1 e (interpret (emit (fun _ : Fin 1 => 2))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hg⟩ :=
    verified_reduction (m := 1) (by decide) (fun _ => 2) (fun _ => by norm_num)
  apply (hg e).2.1
  rintro ⟨I,hI⟩
  rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin] at hI
  have hc := Finset.card_le_univ I
  rw [Fintype.card_fin] at hc
  have h : I.card = 0 ∨ I.card = 1 := by omega
  rcases h with h|h <;> norm_num [h] at hI
