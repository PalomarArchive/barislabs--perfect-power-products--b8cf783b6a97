module

public import Problem34.Supply
public import Problem34.BalanceBlocks

@[expose] public section

/-!
# Summing over large-prime labels

The same comparison bounds the number of labels from below and the sum
of multiplicities from above. The cutoff is uniform in the number of blocks,
so the block count can grow with the interval.
-/

namespace Problem34
open Real Finset Filter
open scoped Classical

variable {k q : ℕ}

/-- The weighted count of constructions for every nonnegative observable. -/
theorem eventually_block_sums (copies : WitnessPattern k q → ℕ) (hq : 0 < q) :
    ∀ᶠ N : ℕ in atTop, ∀ {m : ℕ} {M R : ℝ}
      {A : Finset (Fin m × PatternSlot copies → ℕ)}, SampleSupply M R N A →
      ∀ f : (Fin m × PatternSlot copies → ℕ) → ℝ, (∀ p, 0 ≤ f p) →
        let X := (N : ℝ) ^ k / log N ^ k
        let W := ∑ p ∈ A, reciprocalWeight p * f p
        let T := ∑ e ∈ blockConstructions copies N A, f e.1
        (log 2 / 8) ^ k * X * W ≤ T ∧ T ≤ (3 * log 4) ^ k * X * W := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (balanceChoices_card_bounds_uniform.{0} k)] with N hN
  intro m M R A ha f hf
  let X := (N : ℝ) ^ k / log N ^ k
  let C := fun p : Fin m × PatternSlot copies → ℕ =>
    balanceChoices (balanceScale q (blockPattern copies) p N)
  have h (p) (hp : p ∈ A) :
      (log 2 / 8) ^ k * X * (reciprocalWeight p * f p) ≤ (C p).card * f p ∧
      (C p).card * f p ≤ (3 * log 4) ^ k * X * (reciprocalWeight p * f p) := by
    have hb := hN hq (fun x => (ha.prime p hp x).pos) (blockPattern_sum copies)
      (ha.small p hp)
    have he (a : ℝ) : a * X * (reciprocalWeight p * f p) =
        a * ((N : ℝ) ^ k / ((∏ x, (p x : ℝ)) * log N ^ k)) * f p := by
      rw [reciprocalWeight, sampleWeight, prod_div_distrib, prod_const_one]
      simp only [X, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he, he]
    exact ⟨mul_le_mul_of_nonneg_right hb.1 (hf p), mul_le_mul_of_nonneg_right hb.2 (hf p)⟩
  have hs : ∑ e ∈ blockConstructions copies N A, f e.1 = ∑ p ∈ A, (C p).card * f p := by
    rw [blockConstructions, sum_sigma]
    simp [C]
  dsimp only
  rw [hs, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun p hp => (h p hp).1, sum_le_sum fun p hp => (h p hp).2⟩

end Problem34
