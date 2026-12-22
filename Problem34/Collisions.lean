module

public import Problem34.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Counting repeated constructions by their collisions

Different labels may produce the same forbidden tuple. For each label choose
a row hit by a deletion set. Cauchy–Schwarz applied to the fibres of this
choice bounds the size of the deletion set using only within-row collisions.
-/

open Finset
namespace Problem34

/-- Cauchy–Schwarz counts all pairs of labels in the same fibre. -/
private theorem fibre_square_bound {α β : Type*} [DecidableEq β] (E : Finset α)
    (T : Finset β) (g : α → β) (hg : ∀ e ∈ E, g e ∈ T) :
    E.card ^ 2 ≤ T.card * ∑ e ∈ E, (E.filter fun u => g u = g e).card := by
  let f := fun t => (E.filter fun u => g u = t).card
  have h₁ : ∑ t ∈ T, f t = E.card := (card_eq_sum_card_fiberwise hg).symm
  have h₂ : ∑ t ∈ T, (f t)^2 = ∑ e ∈ E, f (g e) := by
    simpa [f, sq] using sum_fiberwise_of_maps_to' hg f
  have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) f
  simpa [h₁, h₂] using h

/-- A lower bound with arbitrary label multiplicity and no disjointness hypothesis. -/
theorem deletionCount_collision_bound {kind : TupleKind} {k d n : ℕ} (hk : 0 < k)
    {α : Type*} (E : Finset α) (a : α → Fin k → ℕ)
    (ha : ∀ e ∈ E, ∀ i, a e i ∈ Icc 1 n) (hbad : ∀ e ∈ E, Forbidden kind d (a e)) :
    E.card ^ 2 ≤ k * deletionCount kind k d n hk *
      ∑ i, ∑ e ∈ E, (E.filter fun u => a u i = a e i).card := by
  classical
  obtain ⟨D, hD, hcard⟩ := deletionCount_spec kind k d n hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hhit (e : α) (he : e ∈ E) :=
    (isDeletion_iff_hits hD.1).mp hD (a e) (ha e he) (hbad e he)
  choose! i hi using hhit
  let g := fun e => (i e, a e (i e))
  have hg (e) (he : e ∈ E) : g e ∈ univ ×ˢ D := mem_product.mpr ⟨mem_univ _, hi e he⟩
  apply (fibre_square_bound E _ g hg).trans
  rw [card_product, card_univ, Fintype.card_fin, hcard, sum_comm (s := univ)]
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun e _ => ?_
  apply le_trans _ (single_le_sum (f := fun j => (E.filter fun u => a u j = a e j).card)
    (fun _ _ => Nat.zero_le _) (mem_univ (i e)))
  apply card_le_card
  intro u hu
  obtain ⟨hu, he⟩ := mem_filter.mp hu
  have h₁ : i u = i e := congrArg Prod.fst he
  have h₂ : a u (i u) = a e (i e) := congrArg Prod.snd he
  exact mem_filter.mpr ⟨hu, h₁ ▸ h₂⟩

end Problem34
