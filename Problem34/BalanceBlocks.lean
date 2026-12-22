module

public import Problem34.BalanceConstruction
public import Problem34.Slots
public import Mathlib.Data.Finset.Sigma

@[expose] public section

/-! The construction labels supplied by a family of small-prime block samples. -/

namespace Problem34

open Finset
open scoped BigOperators

noncomputable section

variable {k q m : ℕ}

/-- The pattern at a slot is independent of its block number. -/
def blockPattern (copies : WitnessPattern k q → ℕ)
    (x : Fin m × PatternSlot copies) (i : Fin k) : ℕ := x.2.1.val i

/-- Each labelled block slot has the prescribed exponent sum. -/
theorem blockPattern_sum (copies : WitnessPattern k q → ℕ) (x : Fin m × PatternSlot copies) :
    ∑ i, blockPattern copies x i = q := x.2.1.prop

/-- Each label consists of a small-prime sample and a choice of balancing primes. -/
abbrev BlockConstruction (m : ℕ) (copies : WitnessPattern k q → ℕ) :=
  Σ _ : Fin m × PatternSlot copies → ℕ, Fin k → ℕ

/-- Keep all valid small-prime and balancing-prime labels. -/
def blockConstructions (copies : WitnessPattern k q → ℕ) (N : ℝ)
    (A : Finset (Fin m × PatternSlot copies → ℕ)) : Finset (BlockConstruction m copies) :=
  A.sigma fun p => balanceChoices (balanceScale q (blockPattern copies) p N)

/-- The sample and the balancing choice are the two tests for a construction label. -/
theorem mem_blockConstructions {copies : WitnessPattern k q → ℕ} {N : ℝ}
    {A : Finset (Fin m × PatternSlot copies → ℕ)} {e : BlockConstruction m copies} :
    e ∈ blockConstructions copies N A ↔
      e.1 ∈ A ∧ e.2 ∈ balanceChoices (balanceScale q (blockPattern copies) e.1 N) :=
  Finset.mem_sigma

/-- The forbidden tuple represented by a block construction label. -/
def blockTuple (copies : WitnessPattern k q → ℕ) (e : BlockConstruction m copies) : Fin k → ℕ :=
  balancedTuple q (blockPattern copies) e.1 e.2

/-- Each block construction gives a forbidden tuple with the claimed interval bounds. -/
theorem blockTuple_spec {copies : WitnessPattern k q → ℕ} {N : ℕ}
    {A : Finset (Fin m × PatternSlot copies → ℕ)} {e : BlockConstruction m copies}
    (hN : 81 ≤ N) (hq : 0 < q) (he : e ∈ blockConstructions copies N A)
    (hp : ∀ x, (e.1 x).Prime) (hprod : (∏ x, (e.1 x : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Forbidden .distinct (k + q) (blockTuple copies e) ∧
      (∀ i, blockTuple copies e i ∈ Icc 1 (N ^ (k + q))) ∧
      (∀ i, (N : ℝ) ^ (k + q) / 8 ^ (k + q) ≤ (blockTuple copies e i : ℝ) ∧
        (blockTuple copies e i : ℝ) ≤ (N : ℝ) ^ (k + q)) :=
  balancedTuple_of_choice hN hq hp (blockPattern_sum copies) hprod (mem_blockConstructions.mp he).2

end

end Problem34
