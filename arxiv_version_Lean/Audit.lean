import HinfSimple

open HinfSimple

#check @HinfSimple.verified_reduction
#print axioms HinfSimple.verified_reduction
#check @HinfSimple.strictFit_of_split
#print axioms HinfSimple.strictFit_of_split
#check @HinfSimple.split_of_fits
#print axioms HinfSimple.split_of_fits
#check @HinfSimple.read_approximate_value
#print axioms HinfSimple.read_approximate_value
#check @HinfSimple.read_binary_places
#print axioms HinfSimple.read_binary_places
#check @HinfSimple.optimumVersion_false
#print axioms HinfSimple.optimumVersion_false
#check @HinfSimple.decision_transfer
#print axioms HinfSimple.decision_transfer
#check @HinfSimple.exists_reduced
#print axioms HinfSimple.exists_reduced

-- The definitions that the statement uses.
#print HinfSimple.ProductPartition
#print HinfSimple.RatCoeffs
#print HinfSimple.Target
#print HinfSimple.Fits
#print HinfSimple.FitsVersion
#print HinfSimple.FitsUnstable
#print HinfSimple.StrictFit
#print HinfSimple.feasibleBounds
#print HinfSimple.optimum
#print HinfSimple.boundsVersion
#print HinfSimple.optimumVersion
#print HinfSimple.inputLength
#print HinfSimple.margin

/-- The integers 2, 2 can be split, so the instance has a good approximation of order two. -/
example : Fits 2 (target ![2, 2]) := by
  obtain ⟨_, _, _, _, h, _⟩ := verified_reduction (m := 2) (by decide) (a := ![2, 2]) (by decide)
  exact h.mp ⟨{0}, by decide⟩

/-- The integers 2, 3, 6 can be split: `2 * 3 = 6`. -/
example : Fits 3 (target ![2, 3, 6]) := by
  obtain ⟨_, _, _, _, h, _⟩ := verified_reduction (m := 3) (by decide) (a := ![2, 3, 6]) (by decide)
  exact h.mp ⟨{0, 1}, by decide⟩

/-- The integers 2, 3 cannot be split, so no approximation of order two has error at most one,
not even an unstable one. -/
example : ¬ FitsUnstable 2 (target ![2, 3]) := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ :=
    verified_reduction (m := 2) (by decide) (a := ![2, 3]) (by decide)
  rw [← h]
  unfold ProductPartition
  decide

/-- For a single integer 2 the optimal error is at least one, for all four versions. -/
example (e c : Bool) : 1 ≤ optimumVersion 1 e c (target ![2]) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ :=
    verified_reduction (m := 1) (by decide) (a := ![2]) (by decide)
  refine (h e c).2 ?_
  unfold ProductPartition
  decide
