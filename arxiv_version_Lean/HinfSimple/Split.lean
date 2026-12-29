import HinfSimple.Construction
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Lemma 4: Product Partition and the integers `b_k`

* `ProductPartition a` is the input problem.
* `bb a p` lists the `2m` integers `p_i` and `a_i p_i`.
* `split_iff` is Lemma 4.
* `prim a i` is the `i`-th prime that divides none of the `a_j`. By `prim_le` it is at most
  `4 ℓ²`, where `ℓ` is the input length, so it can be found by trial division.
-/

open Finset

namespace HinfSimple

/-- The input predicate uses natural number multiplication throughout. -/
def ProductPartition {m : ℕ} (a : Fin m → ℕ) : Prop :=
  ∃ I : Finset (Fin m), (∏ i ∈ I, a i) = ∏ i ∈ Iᶜ, a i

/-- Distinct primes that divide none of the integers `a_j`. -/
structure GoodPrimes {m : ℕ} (a p : Fin m → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  ndvd : ∀ i j, ¬ p i ∣ a j

/-- The integers `b_k` of the paper: the primes `p_i` and the products `a_i p_i`. -/
def bb {m : ℕ} (a p : Fin m → ℕ) : Fin m ⊕ Fin m → ℕ
  | .inl i => p i
  | .inr i => a i * p i

section Lemma4
variable {m : ℕ} {a p : Fin m → ℕ} (hp : GoodPrimes a p)
include hp

/-- The prime `p_i` divides only the two integers `p_i` and `a_i p_i`. -/
theorem prime_dvd_bb {i : Fin m} {k : Fin m ⊕ Fin m} (h : p i ∣ bb a p k) :
    k = .inl i ∨ k = .inr i := by
  rcases k with j | j
  · left
    have := (Nat.prime_dvd_prime_iff_eq (hp.prime i) (hp.prime j)).mp h
    rw [hp.inj this]
  · right
    rcases (hp.prime i).dvd_mul.mp h with h | h
    · exact absurd h (hp.ndvd i j)
    · have := (Nat.prime_dvd_prime_iff_eq (hp.prime i) (hp.prime j)).mp h
      rw [hp.inj this]

theorem bb_adm (hm : 1 ≤ m) (ha : ∀ i, 2 ≤ a i) : Adm m (bb a p) where
  one_le := hm
  card := by simp; omega
  two_le := by
    rintro (i | i)
    · exact (hp.prime i).two_le
    · have h₁ := (hp.prime i).two_le
      have h₂ := ha i
      change 2 ≤ a i * p i
      nlinarith
  inj := by
    have key : ∀ i j, p i ≠ a j * p j := by
      intro i j h
      have h₁ : p j ∣ p i := by rw [h]; exact Dvd.intro_left _ rfl
      have h₂ := (Nat.prime_dvd_prime_iff_eq (hp.prime j) (hp.prime i)).mp h₁
      have h₃ := ha j
      have h₄ := (hp.prime j).pos
      rw [← h₂] at h
      nlinarith
    rintro (i | i) (j | j) h
    · exact congrArg _ (hp.inj h)
    · exact absurd h (key i j)
    · exact absurd h.symm (key j i)
    · have h₁ : p i ∣ bb a p (.inr j) := by rw [← h]; exact Dvd.intro_left _ rfl
      rcases prime_dvd_bb hp h₁ with h₂ | h₂
      · exact absurd h₂ (by simp)
      · exact h₂.symm

omit hp in
/-- If `J` selects exactly one of `p_i` and `a_i p_i` for every `i`, then the product over `J`
is `∏ p_i` times the product of the selected `a_i`. -/
theorem prod_choice (J : Finset (Fin m ⊕ Fin m)) (hJ : ∀ i, .inl i ∈ J ↔ .inr i ∉ J) :
    ∏ k ∈ J, bb a p k = (∏ i, p i) * ∏ i ∈ univ.filter (fun i => .inr i ∈ J), a i := by
  have h₁ : ∏ k ∈ J, bb a p k = ∏ k, if k ∈ J then bb a p k else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [h₁, Fintype.prod_sum_type, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : (.inr i : Fin m ⊕ Fin m) ∈ J
  · rw [if_neg (fun hh => (hJ i).mp hh h), if_pos h, if_pos h]
    change 1 * (a i * p i) = p i * a i
    ring
  · rw [if_pos ((hJ i).mpr h), if_neg h, if_neg h]
    rfl

/-- If the products over `J` and its complement agree, then `J` selects exactly one of `p_i` and
`a_i p_i` for every `i`. -/
theorem choice_of_eq {J : Finset (Fin m ⊕ Fin m)}
    (h : ∏ k ∈ J, bb a p k = ∏ k ∈ Jᶜ, bb a p k) (i : Fin m) : .inl i ∈ J ↔ .inr i ∉ J := by
  -- a prime that divides one side divides the other side
  have key : ∀ S : Finset (Fin m ⊕ Fin m), ∏ k ∈ S, bb a p k = ∏ k ∈ Sᶜ, bb a p k →
      .inl i ∈ S → .inr i ∈ S → False := by
    intro S hS h₁ h₂
    have h₃ : p i ∣ ∏ k ∈ Sᶜ, bb a p k := by
      rw [← hS]; exact dvd_prod_of_mem (bb a p) h₁
    obtain ⟨k, hk, hd⟩ := ((hp.prime i).prime.dvd_finset_prod_iff _).mp h₃
    rcases prime_dvd_bb hp hd with rfl | rfl
    · exact (mem_compl.mp hk) h₁
    · exact (mem_compl.mp hk) h₂
  constructor
  · exact fun h₁ h₂ => key J h h₁ h₂
  · intro h₂
    by_contra h₁
    exact key Jᶜ (by rw [compl_compl]; exact h.symm) (mem_compl.mpr h₁) (mem_compl.mpr h₂)

/-- Lemma 4. -/
theorem split_iff : ProductPartition a ↔
    ∃ J : Finset (Fin m ⊕ Fin m), J.card = m ∧ ∏ k ∈ J, bb a p k = ∏ k ∈ Jᶜ, bb a p k := by
  classical
  have hpos : 0 < ∏ i, p i := prod_pos fun i _ => (hp.prime i).pos
  -- the complement selects the other integer
  have hcompl : ∀ {J : Finset (Fin m ⊕ Fin m)}, (∀ i, .inl i ∈ J ↔ .inr i ∉ J) →
      (∀ i, .inl i ∈ Jᶜ ↔ .inr i ∉ Jᶜ) := by
    intro J hJ i
    rw [mem_compl, mem_compl, hJ i]
  have hfilter : ∀ J : Finset (Fin m ⊕ Fin m), univ.filter (fun i => .inr i ∈ Jᶜ) =
      (univ.filter fun i => .inr i ∈ J)ᶜ := by
    intro J; ext i; simp
  constructor
  · rintro ⟨I, hI⟩
    set J : Finset (Fin m ⊕ Fin m) := univ.filter fun k => Sum.elim (fun i => i ∉ I) (fun i => i ∈ I) k
      with hJdef
    have hinl : ∀ i, (.inl i : Fin m ⊕ Fin m) ∈ J ↔ i ∉ I := fun i => by simp [hJdef]
    have hinr : ∀ i, (.inr i : Fin m ⊕ Fin m) ∈ J ↔ i ∈ I := fun i => by simp [hJdef]
    have hJ : ∀ i, .inl i ∈ J ↔ .inr i ∉ J := fun i => by rw [hinl, hinr]
    have hf : (univ.filter fun i => (.inr i : Fin m ⊕ Fin m) ∈ J) = I := by
      ext i; simp [hinr]
    refine ⟨J, ?_, ?_⟩
    · have h₁ : J.card = ∑ k, if k ∈ J then 1 else 0 := by
        rw [sum_boole]; simp
      rw [h₁, Fintype.sum_sum_type, ← sum_add_distrib]
      calc ∑ i : Fin m, ((if (.inl i : Fin m ⊕ Fin m) ∈ J then 1 else 0) +
            (if (.inr i : Fin m ⊕ Fin m) ∈ J then 1 else 0)) = ∑ _i : Fin m, 1 := by
            refine sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ I <;> simp [hinl, hinr, hi]
        _ = m := by simp
    · rw [prod_choice J hJ, prod_choice Jᶜ (hcompl hJ), hfilter, hf, hI]
  · rintro ⟨J, _, hJ⟩
    have hc := choice_of_eq hp hJ
    refine ⟨univ.filter fun i => .inr i ∈ J, ?_⟩
    rw [prod_choice J hc, prod_choice Jᶜ (hcompl hc), hfilter] at hJ
    exact Nat.eq_of_mul_eq_mul_left hpos hJ

end Lemma4

/-! ## Small primes -/

/-- The primes that divide none of the integers. -/
def IsNew {m : ℕ} (a : Fin m → ℕ) (q : ℕ) : Prop := q.Prime ∧ ∀ j, ¬ q ∣ a j

/-- The `i`-th prime, counted from zero, that divides none of the integers. -/
noncomputable def prim {m : ℕ} (a : Fin m → ℕ) (i : Fin m) : ℕ := Nat.nth (IsNew a) i

section Primes
variable {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 2 ≤ a i)
include ha

theorem isNew_infinite : (setOf (IsNew a)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (n + ∑ j, a j + 1)
  refine ⟨q, ⟨hp, fun j hd => ?_⟩, by omega⟩
  have h₁ := Nat.le_of_dvd (by have := ha j; omega) hd
  have h₂ : a j ≤ ∑ j, a j := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

theorem prim_good : GoodPrimes a (prim a) where
  prime i := (Nat.nth_mem_of_infinite (isNew_infinite ha) i).1
  inj _ _ h := Fin.ext (Nat.nth_injective (isNew_infinite ha) h)
  ndvd i := (Nat.nth_mem_of_infinite (isNew_infinite ha) i).2

omit ha in
/-- There are at least `k` primes up to `4 k²`. This elementary bound of Chebyshev type comes
from the central binomial coefficient: `4^n < n (2n choose n) ≤ n (2n)^π(2n)`. -/
theorem le_count_prime {k : ℕ} (hk : 1 ≤ k) : k ≤ Nat.count Nat.Prime (4 * k ^ 2 + 1) := by
  rcases Nat.lt_or_ge k 2 with h1 | h2
  · have : k = 1 := by omega
    subst this
    decide
  set n := 2 * k ^ 2 with hn
  have h2n : 2 * n = (2 * k) ^ 2 := by rw [hn]; ring
  have hn4 : 4 ≤ n := by nlinarith
  set c := Nat.count Nat.Prime (2 * n + 1) with hc
  -- `(2n choose n) ≤ (2n)^c`
  have h₁ : Nat.centralBinom n ≤ (2 * n) ^ c := by
    have hcard : c = ((range (2 * n + 1)).filter Nat.Prime).card := by
      rw [hc, Nat.count_eq_card_filter_range]
    rw [hcard, ← prod_const, prod_filter]
    conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom n]
    refine prod_le_prod' fun q _ => ?_
    split_ifs with hq
    · rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    · rw [Nat.factorization_eq_zero_of_non_prime _ hq, pow_zero]
  have h₂ : 4 ^ n < (2 * n) ^ (c + 1) := by
    calc 4 ^ n < n * Nat.centralBinom n := Nat.four_pow_lt_mul_centralBinom n hn4
      _ ≤ (2 * n) * (2 * n) ^ c := Nat.mul_le_mul (by omega) h₁
      _ = (2 * n) ^ (c + 1) := by rw [pow_succ, mul_comm]
  -- `2k ≤ 2^k`
  have h₃ : 2 * k ≤ 2 ^ k := by
    have : ∀ j : ℕ, 2 * (j + 1) ≤ 2 ^ (j + 1) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact this j
  have h₄ : 2 ^ (2 * n) < 2 ^ (2 * k * (c + 1)) := by
    calc 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      _ < (2 * n) ^ (c + 1) := h₂
      _ = (2 * k) ^ (2 * (c + 1)) := by rw [h2n, ← pow_mul]
      _ ≤ (2 ^ k) ^ (2 * (c + 1)) := Nat.pow_le_pow_left h₃ _
      _ = 2 ^ (2 * k * (c + 1)) := by rw [← pow_mul]; ring_nf
  have h₅ : 2 * n < 2 * k * (c + 1) := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h₄
  have h₆ : 2 * k * (2 * k) < 2 * k * (c + 1) := by
    calc 2 * k * (2 * k) = 2 * n := by rw [hn]; ring
      _ < _ := h₅
  have h₇ : 2 * k < c + 1 := lt_of_mul_lt_mul_left h₆ (Nat.zero_le _)
  have h₈ : 4 * k ^ 2 = 2 * n := by rw [hn]; ring
  rw [h₈]
  omega

/-- The number of input bits, with separators. -/
def inputLength {m : ℕ} (a : Fin m → ℕ) : ℕ := 2 + m + ∑ i, (a i).size

/-- The chosen primes are at most `4 ℓ²`, where `ℓ` is the input length. The product of the `a_j`
has at most `log₂ (∏ a_j)` prime factors, so only few primes are skipped. -/
theorem prim_le (i : Fin m) : prim a i ≤ 4 * inputLength a ^ 2 := by
  classical
  set A := ∏ j, a j with hA
  set S := ∑ j, (a j).size with hS
  have hA0 : A ≠ 0 := prod_ne_zero_iff.mpr fun j _ => by have := ha j; omega
  -- the number `d` of prime factors of `A`
  have h₁ : 2 ^ A.primeFactors.card ≤ A := by
    calc 2 ^ A.primeFactors.card = ∏ _q ∈ A.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ q ∈ A.primeFactors, q :=
          prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
      _ ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) (Nat.prod_primeFactors_dvd A)
  have h₂ : A < 2 ^ S := by
    have : ∀ s : Finset (Fin m), ∏ j ∈ s, a j ≤ 2 ^ ∑ j ∈ s, (a j).size := by
      intro s
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod' fun j _ => (Nat.lt_size_self (a j)).le
    have hne : (univ : Finset (Fin m)).Nonempty := ⟨i, mem_univ i⟩
    have h3 : a i < 2 ^ (a i).size := Nat.lt_size_self (a i)
    rw [hA, hS, ← mul_prod_erase univ a (mem_univ i),
      ← add_sum_erase univ (fun j => (a j).size) (mem_univ i), pow_add]
    refine Nat.mul_lt_mul_of_lt_of_le h3 (this _) ?_
    positivity
  have h₃ : A.primeFactors.card < S := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h₁.trans_lt h₂)
  -- count the primes up to `4 n²`
  set n := (i : ℕ) + A.primeFactors.card + 1 with hn
  have h₄ : (i : ℕ) < Nat.count (IsNew a) (4 * n ^ 2 + 1) := by
    have h5 : n ≤ ((range (4 * n ^ 2 + 1)).filter Nat.Prime).card := by
      have h8 := le_count_prime (k := n) (by omega)
      rwa [Nat.count_eq_card_filter_range] at h8
    have h9 : (i : ℕ) < ((range (4 * n ^ 2 + 1)).filter (IsNew a)).card → (i : ℕ) <
        Nat.count (IsNew a) (4 * n ^ 2 + 1) := by
      rw [Nat.count_eq_card_filter_range]; exact id
    apply h9
    have h6 : (range (4 * n ^ 2 + 1)).filter Nat.Prime ⊆
        (range (4 * n ^ 2 + 1)).filter (IsNew a) ∪ A.primeFactors := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      by_cases hd : ∀ j, ¬ q ∣ a j
      · exact mem_union_left _ (mem_filter.mpr ⟨hq1, hq2, hd⟩)
      · push_neg at hd
        obtain ⟨j, hj⟩ := hd
        exact mem_union_right _ (Nat.mem_primeFactors.mpr
          ⟨hq2, hj.trans (dvd_prod_of_mem a (mem_univ j)), hA0⟩)
    have h7 := (card_le_card h6).trans (card_union_le _ _)
    omega
  have h₅ : prim a i < 4 * n ^ 2 + 1 := Nat.nth_lt_of_lt_count h₄
  have h₆ : n ≤ inputLength a := by
    have := i.isLt
    unfold inputLength
    omega
  calc prim a i ≤ 4 * n ^ 2 := Nat.lt_succ_iff.mp h₅
    _ ≤ 4 * inputLength a ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h₆ 2)

end Primes

end HinfSimple
