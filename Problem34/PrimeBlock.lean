module

public import Problem34.BlockGaps

@[expose] public section

/-!
# One fixed block with a strict gain

The same block of labelled slots can be used for every scale of small primes.
There is one upper bound D for the permutation scores in all rows and subspaces.
The strict gain absorbs any fixed gap H between the block width and the mass
available for the next prime.
-/

namespace Problem34
open Finset Real
variable {k q : ℕ}

/-- A finite block whose mass beats every possible fixed-row score. -/
structure PrimeBlock (k q : ℕ) (H : ℝ) where
  mass : ℕ
  copies : WitnessPattern k q → ℕ
  score : ℝ
  mass_pos : 0 < mass
  score_pos : 0 < score
  symmetric : ∀ σ : Equiv.Perm (Fin k), ∀ c, copies (patternPerm σ c) = copies c
  score_bound : ∀ i : Fin k, ∀ V ≤ rowSpace i,
    patternScore (slotVector copies) (mass + H) V ≤ score
  gain : exp (k * ((mass : ℝ) + H)) * score < (mass : ℝ) ^ Fintype.card (PatternSlot copies)

/-- The two strict entropy inequalities yield a single finite block. -/
theorem primeBlock_of_witness (hk : 0 < k) {P : WitnessPattern k q → ℝ}
    (hP : IsEntropyWitness P) {H : ℝ} (hH : 0 ≤ H) : Nonempty (PrimeBlock k q H) := by
  obtain ⟨N, m, hN, hm, h₁, h₂⟩ := exists_block_gaps hP H
  let R := (N : ℝ) + H
  let A := (↑(∏ c, (m c).factorial) : ℝ)
  let B := fun i => (↑(∏ j, (slotMarginal m i j).factorial) : ℝ) * exp (-R * (k - (2 : ℝ)))
  obtain ⟨i, _, hi⟩ := exists_max_image univ B ⟨⟨0, hk⟩, mem_univ _⟩
  have ha : 0 < A := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
  refine ⟨⟨N, m, max A (B i), hN, ha.trans_le (le_max_left _ _), hm, ?_, ?_⟩⟩
  · intro t V hv
    exact (slot_score_le m hm (show 0 ≤ R by unfold R; positivity) t V hv).trans
      (max_le_max le_rfl (hi t (mem_univ t)))
  · change exp (k * R) * max A (B i) < _
    rw [mul_max_of_nonneg _ _ (exp_pos _).le, max_lt_iff]
    refine ⟨h₁, ?_⟩
    dsimp only [B]
    rw [mul_left_comm, ← exp_add, show k * R + -R * (k - (2 : ℝ)) = 2 * R by ring,
      mul_comm]
    exact h₂ i

end Problem34
