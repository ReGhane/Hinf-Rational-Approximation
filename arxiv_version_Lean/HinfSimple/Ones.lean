import HinfSimple.Split

/-!
# Integers equal to one

The construction assumes `a_i ≥ 2`. Integers equal to one do not change the products, so they
can be dropped. If all integers are one, the input `2, 2` is equivalent.
-/

open Finset

namespace HinfSimple

theorem partition_iff_sq {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i) :
    ProductPartition a ↔ ∃ I : Finset (Fin m), (∏ i ∈ I, a i) ^ 2 = ∏ i, a i := by
  refine exists_congr fun I => ?_
  have h₁ : 0 < ∏ i ∈ I, a i := prod_pos fun i _ => ha i
  rw [← prod_mul_prod_compl I a, pow_two]
  exact ⟨fun h => by rw [← h], fun h => Nat.eq_of_mul_eq_mul_left h₁ h⟩

/-- Integers equal to one can be dropped. -/
theorem partition_drop_ones {m n : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 1 ≤ a i) (f : Fin n ↪ Fin m)
    (h : ∀ i, i ∉ Set.range f → a i = 1) :
    ProductPartition a ↔ ProductPartition fun j => a (f j) := by
  have hall : ∏ i, a i = ∏ j, a (f j) := by
    rw [← prod_map univ f a]
    refine (prod_subset (subset_univ _) fun i _ hi => h i fun ⟨j, hj⟩ => hi ?_).symm
    exact mem_map.mpr ⟨j, mem_univ j, hj⟩
  rw [partition_iff_sq ha, partition_iff_sq fun j => ha (f j), hall]
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨univ.filter fun j => f j ∈ I, ?_⟩
    rw [← hI, ← prod_map _ f a]
    congr 1
    refine prod_subset (fun i hi => ?_) fun i hi hi' => h i fun ⟨j, hj⟩ => hi' ?_
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2
    · exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, by rw [hj]; exact hi⟩, hj⟩
  · rintro ⟨I, hI⟩
    exact ⟨I.map f, by rw [prod_map]; exact hI⟩

/-- Every input of positive integers has an equivalent input of integers at least two, which is
longer by at most four bits. -/
theorem exists_reduced {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i) :
    ∃ (n : ℕ) (a' : Fin n → ℕ), 1 ≤ n ∧ (∀ i, 2 ≤ a' i) ∧
      (ProductPartition a ↔ ProductPartition a') ∧ inputLength a' ≤ inputLength a + 4 := by
  classical
  set S : Finset (Fin m) := univ.filter fun i => 2 ≤ a i with hS
  by_cases h0 : S.card = 0
  · -- all integers are one
    have h1 : ∀ i, a i = 1 := by
      intro i
      have : i ∉ S := by rw [card_eq_zero.mp h0]; exact notMem_empty i
      have h2 : ¬ 2 ≤ a i := fun hh => this (mem_filter.mpr ⟨mem_univ i, hh⟩)
      have := ha i
      omega
    refine ⟨2, fun _ => 2, by norm_num, fun _ => le_rfl, ?_, ?_⟩
    · refine iff_of_true ⟨∅, by simp [h1]⟩ ⟨{0}, by decide⟩
    · have h2 : ∑ i, (a i).size = m := by simp [h1]
      have h3 : Nat.size 2 = 2 := Nat.size_pow (n := 1)
      unfold inputLength
      rw [h2]
      simp only [h3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
  · set f : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding with hf
    have hfS : ∀ j, f j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
    refine ⟨S.card, fun j => a (f j), Nat.pos_of_ne_zero h0, fun j => (mem_filter.mp (hfS j)).2,
      partition_drop_ones ha f fun i hi => ?_, ?_⟩
    · have h2 : i ∉ S := by
        intro hh
        have h3 : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hh
        exact hi h3
      have h2 : ¬ 2 ≤ a i := fun hh => h2 (mem_filter.mpr ⟨mem_univ i, hh⟩)
      have := ha i
      omega
    · have h1 : S.card ≤ m := by
        have := card_le_univ S
        rwa [Fintype.card_fin] at this
      have h2 : ∑ j, (a (f j)).size ≤ ∑ i, (a i).size := by
        rw [← sum_map univ f fun i => (a i).size]
        exact sum_le_sum_of_subset (subset_univ _)
      change 2 + S.card + ∑ j, (a (f j)).size ≤ 2 + m + ∑ i, (a i).size + 4
      omega

end HinfSimple
