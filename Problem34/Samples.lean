module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Choosing distinct primes with weights

Insert one slot at a time. A lower bound for the mass remaining after previous
choices multiplies over the slots. The same argument works for reciprocal
weights on the small primes and counting measure on the balancing primes.
-/

open Finset
namespace Problem34
open scoped Classical

variable {S : Type*}

/-- Extend a partial injection, padding positions outside the current set with zero. -/
private theorem sample_aux (P : S → Finset ℕ) (w : S → ℕ → ℝ) (b : S → ℝ)
    (hw : ∀ i p, 0 ≤ w i p) (hb : ∀ i, 0 ≤ b i)
    (s : Finset S)
    (hm : ∀ i ∈ s, ∀ D : Finset ℕ, D.card < s.card → b i ≤ ∑ p ∈ P i \ D, w i p) :
    ∃ E : Finset (S → ℕ),
      (∀ u ∈ E, (∀ j ∈ s, u j ∈ P j) ∧ Set.InjOn u s ∧ ∀ j ∉ s, u j = 0) ∧
      ∏ j ∈ s, b j ≤ ∑ u ∈ E, ∏ j ∈ s, w j (u j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{fun _ => 0}, by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hm
    obtain ⟨E, hE, hmass⟩ := ih fun j hj D hd =>
      hm j (mem_insert_of_mem hj) D (by omega)
    let Q := fun u : S → ℕ => P i \ s.image u
    let F := fun u : S → ℕ => (Q u).image fun p => Function.update u i p
    have hdis : Set.PairwiseDisjoint (↑E) F := by
      intro u hu v hv hne
      apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨p, _, rfl⟩ := mem_image.mp hz
      obtain ⟨r, _, he⟩ := mem_image.mp hz'
      apply hne
      funext j
      by_cases hj : j = i
      · subst j
        rw [(hE u hu).2.2 i hi, (hE v hv).2.2 i hi]
      simpa [hj] using (congrFun he j).symm
    refine ⟨E.biUnion F, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, hu, hv⟩ := mem_biUnion.mp hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      obtain ⟨ha, hno⟩ := mem_sdiff.mp hp
      have hrest (j : S) (hj : j ∈ s) : Function.update u i p j = u j :=
        Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using ha
        rw [hrest j hj]
        exact (hE u hu).1 j hj
      · rw [coe_insert, Set.injOn_insert (show i ∉ (s : Set S) from hi), Function.update_self]
        refine ⟨(hE u hu).2.1.congr (fun j hj => (hrest j hj).symm), ?_⟩
        rintro ⟨j, hj, h⟩
        exact hno (mem_image.mpr ⟨j, hj, (hrest j hj).symm.trans h⟩)
      · intro j hj
        have hji : j ≠ i := fun h => hj (mem_insert.mpr (Or.inl h))
        rw [Function.update_of_ne hji]
        exact (hE u hu).2.2 j fun h => hj (mem_insert_of_mem h)
    · rw [prod_insert hi, sum_biUnion hdis]
      apply (mul_le_mul_of_nonneg_left hmass (hb i)).trans
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      have hrem : b i ≤ ∑ p ∈ Q u, w i p :=
        hm i (mem_insert_self _ _) _ (Nat.lt_succ_of_le card_image_le)
      apply (mul_le_mul_of_nonneg_right hrem (prod_nonneg fun _ _ => hw _ _)).trans
      unfold F
      rw [sum_mul, sum_image (Function.update_injective u i).injOn]
      refine sum_le_sum fun p _ => ?_
      rw [prod_insert hi, Function.update_self]
      refine le_of_eq (congrArg _ (prod_congr rfl fun j hj => ?_))
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

/-- Simultaneously sample all slots without replacement. -/
theorem exists_distinct_samples [Fintype S] (P : S → Finset ℕ) (w : S → ℕ → ℝ)
    (b : S → ℝ) (hw : ∀ i p, 0 ≤ w i p) (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i, ∀ D : Finset ℕ, D.card < Fintype.card S → b i ≤ ∑ p ∈ P i \ D, w i p) :
    ∃ E : Finset (S → ℕ), (∀ u ∈ E, (∀ j, u j ∈ P j) ∧ Function.Injective u) ∧
      ∏ j, b j ≤ ∑ u ∈ E, ∏ j, w j (u j) := by
  obtain ⟨E, he, hc⟩ := sample_aux P w b hw hb univ (by simpa using hm)
  exact ⟨E, by simpa using he, hc⟩

end Problem34
