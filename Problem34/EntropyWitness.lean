module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section

/-! A finite symmetric probability distribution on exponent patterns and the
two entropy inequalities used by the fixed-block lower bound. -/

open Finset Real

namespace Problem34

/-- An exponent vector with nonnegative coordinates and prescribed total `q`. -/
abbrev WitnessPattern (k q : ℕ) :=
  {c : Fin k → Fin (q + 1) // ∑ i, (c i : ℕ) = q}

/-- Permute the coordinates, sending the old entry at `i` to the new entry at `σ i`. -/
def patternPerm {k q : ℕ} (σ : Equiv.Perm (Fin k)) : WitnessPattern k q ≃ WitnessPattern k q where
  toFun c :=
    ⟨fun i => c.val (σ.symm i), (Equiv.sum_comp σ.symm (fun i => (c.val i : ℕ))).trans c.prop⟩
  invFun c := ⟨fun i => c.val (σ i), (Equiv.sum_comp σ (fun i => (c.val i : ℕ))).trans c.prop⟩
  left_inv c := by ext i; simp
  right_inv c := by ext i; simp

/-- The specified coordinate convention for a permuted pattern. -/
@[simp] theorem patternPerm_apply_coord {k q : ℕ} (σ : Equiv.Perm (Fin k))
    (c : WitnessPattern k q) (i : Fin k) : (patternPerm σ c).val (σ i) = c.val i := by
  exact congrArg c.val (σ.symm_apply_apply i)

/-- The probability of a single coordinate event. -/
noncomputable def patternMarginal {k q : ℕ} (P : WitnessPattern k q → ℝ)
    (i : Fin k) (j : Fin (q + 1)) : ℝ := ∑ c, if c.val i = j then P c else 0

/-- Shannon entropy of a finite weight vector in natural units. -/
noncomputable def finiteEntropy {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ i, negMulLog (P i)

/-- A symmetric distribution with the joint and marginal entropy required by the block bound. -/
def IsEntropyWitness {k q : ℕ} (P : WitnessPattern k q → ℝ) : Prop :=
  (∀ c, 0 ≤ P c) ∧ (∑ c, P c) = 1 ∧
    (∀ σ : Equiv.Perm (Fin k), ∀ c, P (patternPerm σ c) = P c) ∧
    (k : ℝ) / 2 - 1 + log 2 < finiteEntropy P ∧
    ∀ i : Fin k, log 2 < finiteEntropy (patternMarginal P i)

end Problem34
