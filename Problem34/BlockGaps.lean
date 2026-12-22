module

public import Problem34.FactorialMass
public import Problem34.Slots

@[expose] public section

/-!
# A single finite block from a symmetric distribution

Round 2NP down coordinatewise. The same scale N works for all the finitely
many rows. The fixed overhead H accommodates the prime mass error per block.
-/

open Real Filter Finset
open scoped Topology
namespace Problem34
noncomputable section
variable {k q : ℕ}

/-- Integer multiplicities for the labelled slots. -/
def roundedSlots (P : WitnessPattern k q → ℝ) (N : ℕ) (c : WitnessPattern k q) :=
  ⌊2 * P c * N⌋₊

/-- Rounding a nonnegative multiple of the index preserves its limiting ratio. -/
private theorem rounded_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => (⌊x * N⌋₊ : ℝ) / N) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

/-- The rounded slots also give the prescribed limiting marginal masses. -/
private theorem marginal_tendsto {P : WitnessPattern k q → ℝ} (hP : IsEntropyWitness P)
    (i : Fin k) (j : Fin (q + 1)) :
    Tendsto (fun N : ℕ => (slotMarginal (roundedSlots P N) i j : ℝ) / N)
      atTop (𝓝 (2 * patternMarginal P i j)) := by
  unfold slotMarginal patternMarginal
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, div_eq_mul_inv, sum_mul, mul_sum]
  simp only [← div_eq_mul_inv]
  refine tendsto_finsetSum univ fun c _ => ?_
  by_cases he : c.val i = j
  · simp only [he, if_true]
    exact rounded_tendsto (mul_nonneg (by norm_num) (hP.1 c))
  · simp [he]

/-- A fixed block beats the full and marginal factorial counts simultaneously. -/
theorem exists_block_gaps {P : WitnessPattern k q → ℝ} (hP : IsEntropyWitness P) (H : ℝ) :
    ∃ (N : ℕ) (m : WitnessPattern k q → ℕ), 0 < N ∧
      (∀ σ : Equiv.Perm (Fin k), ∀ c, m (patternPerm σ c) = m c) ∧
      exp (k * ((N : ℝ) + H)) * (↑(∏ c, (m c).factorial) : ℝ) <
        (N : ℝ) ^ Fintype.card (PatternSlot m) ∧
      ∀ i : Fin k, exp (2 * ((N : ℝ) + H)) * (↑(∏ j, (slotMarginal m i j).factorial) : ℝ) <
        (N : ℝ) ^ Fintype.card (PatternSlot m) := by
  have hall := eventually_factorial_gap hP.2.1 hP.2.2.2.1 H (roundedSlots P)
    (fun c => rounded_tendsto (mul_nonneg (by norm_num) (hP.1 c)))
  have hrow (i : Fin k) : ∀ᶠ N : ℕ in atTop,
      exp (2 * ((N : ℝ) + H)) *
        (↑(∏ j, (slotMarginal (roundedSlots P N) i j).factorial) : ℝ) <
      (N : ℝ) ^ (∑ c, roundedSlots P N c) := by
    have hsum : ∑ j, patternMarginal P i j = 1 := by
      unfold patternMarginal
      rw [sum_comm]
      simpa using hP.2.1
    have hgap : (2 : ℝ) / 2 - 1 + log 2 < finiteEntropy (patternMarginal P i) := by
      simpa using hP.2.2.2.2 i
    have he := eventually_factorial_gap hsum hgap H
      (fun N => slotMarginal (roundedSlots P N) i) (marginal_tendsto hP i)
    filter_upwards [he] with N h
    have hid : ∑ j, slotMarginal (roundedSlots P N) i j = ∑ c, roundedSlots P N c := by
      unfold slotMarginal
      rw [sum_comm]
      simp
    rwa [hid] at h
  obtain ⟨N, hN, h₁, h₂⟩ :=
    ((eventually_gt_atTop 0).and (hall.and (eventually_all.mpr hrow))).exists
  refine ⟨N, roundedSlots P N, hN, ?_, ?_, ?_⟩
  · intro σ c
    simp [roundedSlots, hP.2.2.1 σ c]
  · rwa [card_patternSlot]
  · simpa only [card_patternSlot] using h₂

end
end Problem34
