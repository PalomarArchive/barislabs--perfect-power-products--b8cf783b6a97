module

public import Problem34.Endpoints
public import Problem34.EntropyWitness
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Counting permutations by their fibres

A subgroup preserving a colouring injects into the product of the permutation
groups of the colour classes. Use the whole pattern and then a single coordinate
as the two colourings for the endpoint bound.
-/

namespace Problem34
open Finset
noncomputable section
open scoped Classical

/-- Restrict each element of a group preserving a colouring to every colour class. -/
theorem card_le_fibre_factorials {S A : Type*} [Fintype S] [Fintype A]
    (G : Subgroup (Equiv.Perm S)) (f : S → A)
    (h : ∀ σ : G, ∀ x, f (σ.val x) = f x) :
    Nat.card G ≤ ∏ a, (Nat.card {x // f x = a}).factorial := by
  let g (σ : G) (a : A) : Equiv.Perm {x // f x = a} :=
    σ.val.subtypeEquiv fun x => by rw [h σ x]
  have hinj : Function.Injective g := by
    intro σ τ hστ
    apply Subtype.ext
    ext x
    exact congrArg Subtype.val (Equiv.congr_fun (congrFun hστ (f x)) ⟨x, rfl⟩)
  apply (Nat.card_le_card_of_injective g hinj).trans
  simp [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm]

variable {k q : ℕ}

/-- Slots with a prescribed number of copies of each pattern. -/
abbrev PatternSlot (m : WitnessPattern k q → ℕ) := Σ c, Fin (m c)

/-- Real displacement coordinates for a labelled slot. -/
def slotVector (m : WitnessPattern k q → ℕ) (s : PatternSlot m) (i : Fin k) : ℝ :=
  (s.1.val i : ℕ)

/-- The number of slots taking value j in coordinate i. -/
def slotMarginal (m : WitnessPattern k q → ℕ) (i : Fin k) (j : Fin (q + 1)) :=
  ∑ c, if c.val i = j then m c else 0

/-- A fibre contains all copies of the patterns with a particular colour. -/
private theorem fibre_card {A : Type*} [DecidableEq A] (m : WitnessPattern k q → ℕ)
    (f : WitnessPattern k q → A)
    (a : A) : Nat.card {s : PatternSlot m // f s.1 = a} = ∑ c, if f c = a then m c else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones, sum_filter,
    Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : f c = a <;> simp [h]

/-- The group preserving each pattern has at most the product of the pattern factorials. -/
theorem card_patternGroup_bot (m : WitnessPattern k q → ℕ) :
    Nat.card (patternGroup (slotVector m) ⊥) ≤ ∏ c, (m c).factorial := by
  apply le_trans (card_le_fibre_factorials _ (fun s : PatternSlot m => s.1) ?_)
  · refine le_of_eq (prod_congr rfl fun c _ => ?_)
    rw [fibre_card m (fun c => c)]
    simp
  · intro σ s
    have he : slotVector m (σ.val s) = slotVector m s :=
      sub_eq_zero.mp (σ.property s)
    apply Subtype.ext
    funext i
    apply Fin.ext
    unfold slotVector at he
    exact_mod_cast congrFun he i

/-- The fixed-row group has at most the product of the marginal factorials. -/
theorem card_patternGroup_row (m : WitnessPattern k q → ℕ) (i : Fin k) :
    Nat.card (patternGroup (slotVector m) (rowSpace i)) ≤
      ∏ j, (slotMarginal m i j).factorial := by
  apply le_trans (card_le_fibre_factorials _ (fun s : PatternSlot m => s.1.val i) ?_)
  · refine le_of_eq (prod_congr rfl fun j _ => ?_)
    rw [fibre_card m (fun c => c.val i)]
    rfl
  · intro σ s
    have h : slotVector m (σ.val s) i - slotVector m s i = 0 := (σ.property s).1
    apply Fin.ext
    unfold slotVector at h
    exact_mod_cast sub_eq_zero.mp h

end
end Problem34
