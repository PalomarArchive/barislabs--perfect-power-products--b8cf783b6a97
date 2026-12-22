module

public import Mathlib.Data.Real.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Counting permutations of a fixed block of prime labels

The relative index of U inside V counts the cosets of U meeting V. Enlarging
V to the containing group W cannot reduce that count. Applying the resulting
cardinality inequality to the pattern groups bounds their product.
-/

namespace Problem34

/-- Compare the cosets of U meeting V with all its cosets in W. -/
theorem card_subgroup_mul_le {G : Type*} [Group G] [Finite G] (U V W : Subgroup G)
    (hu : U ≤ W) (hv : V ≤ W) :
    Nat.card U * Nat.card V ≤ Nat.card W * Nat.card ↥(U ⊓ V) := by
  have hcard (A B : Subgroup G) (h : A ≤ B) : Nat.card A * A.relIndex B = Nat.card B := by
    simpa only [Subgroup.relIndex_bot_left] using
      Subgroup.relIndex_mul_relIndex ⊥ A B bot_le h
  have hn : U.relIndex W ≠ 0 :=
    right_ne_zero_of_mul ((hcard U W hu).trans_ne Nat.card_pos.ne')
  have hle : (U ⊓ V).relIndex V ≤ U.relIndex W := by
    rw [Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_le_of_le_right hv hn
  rw [← hcard (U ⊓ V) V inf_le_right, ← hcard U W hu, mul_assoc _ (U.relIndex W),
    mul_comm (U.relIndex W)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)

variable {S E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Permutations preserving the class of each pattern modulo a subspace. -/
def patternGroup (c : S → E) (V : Submodule ℝ E) : Subgroup (Equiv.Perm S) where
  carrier := {σ | ∀ i, c (σ i) - c i ∈ V}
  one_mem' := fun i => by simp
  mul_mem' := by
    intro σ τ hσ hτ i
    change c (σ (τ i)) - c i ∈ V
    simpa using V.add_mem (hσ (τ i)) (hτ i)
  inv_mem' := by
    intro σ hσ i
    simpa using V.neg_mem (hσ (σ⁻¹ i))

/-- The permutation counts are multiplicatively supermodular. -/
theorem patternGroup_card_mul_le [Finite S] (c : S → E) (U V : Submodule ℝ E) :
    Nat.card (patternGroup c U) * Nat.card (patternGroup c V) ≤
    Nat.card (patternGroup c (U ⊔ V)) * Nat.card (patternGroup c (U ⊓ V)) := by
  have hinf : patternGroup c (U ⊓ V) = patternGroup c U ⊓ patternGroup c V := by
    ext σ
    change (∀ i, _ ∧ _) ↔ (∀ i, _) ∧ (∀ i, _)
    exact forall_and
  rw [hinf]
  apply card_subgroup_mul_le
  · exact fun σ h i => Submodule.mem_sup_left (h i)
  · exact fun σ h i => Submodule.mem_sup_right (h i)

end Problem34
