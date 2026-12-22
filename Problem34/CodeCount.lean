module

public import Problem34.Greedy
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# A polynomial bound on the number of records

For a type of size n a list of at most k selected points has at most
(k+1)(n+1)^k possible underlying sets.
-/
namespace Problem34
open Finset
open scoped Classical

/-- Sum over cardinalities, bounding each binomial coefficient by a power. -/
theorem card_small_subsets {A : Type*} [Fintype A] (k : ℕ) :
    (univ.powerset.filter fun t : Finset A => t.card ≤ k).card ≤
      (k + 1) * (Fintype.card A + 1) ^ k := by
  let f := fun i => powersetCard i (univ : Finset A)
  have hs : (univ.powerset.filter fun t : Finset A => t.card ≤ k) ⊆
      (range (k + 1)).biUnion f := by
    intro t ht
    refine mem_biUnion.mpr ⟨t.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2), ?_⟩
    exact mem_powersetCard.mpr ⟨subset_univ t, rfl⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _i ∈ range (k + 1), (Fintype.card A + 1) ^ k := by
      refine sum_le_sum fun i hi => ?_
      simp only [f, card_powersetCard, card_univ]
      apply (Nat.choose_le_pow _ _).trans
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = _ := by simp

end Problem34
