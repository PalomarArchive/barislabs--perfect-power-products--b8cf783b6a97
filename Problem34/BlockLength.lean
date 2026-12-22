module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section

/-!
# Choosing the number of blocks

For fixed R and C we fit as many blocks as possible below log N.
The last block stays within one fixed multiplicative factor of log N.
-/

namespace Problem34
open Real Filter
noncomputable section

/-- Number of full blocks below the available scale. -/
def blockLength (R C : ℝ) (N : ℕ) := ⌊(log (log N) - log C) / R⌋₊

/-- There are arbitrarily many blocks as the ambient interval grows. -/
theorem blockLength_tendsto {R : ℝ} (hr : 0 < R) (C : ℝ) :
    Tendsto (blockLength R C) atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hs : Tendsto (fun N : ℕ => log (log N) - log C) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ (-log C) ht
  exact tendsto_nat_floor_atTop.comp (hs.atTop_div_const hr)

/-- Compare the last block and the free scale. -/
theorem blockLength_bounds {R C : ℝ} (hr : 0 < R) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      C * exp (blockLength R C N * R) ≤ log N ∧
      log N ≤ C * exp R * exp (blockLength R C N * R) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with N hN
  change C ≤ log N at hN
  have hp := hc.trans_le hN
  have hn := div_nonneg (sub_nonneg.mpr (log_le_log hc hN)) hr.le
  have hl := (le_div_iff₀ hr).mp (Nat.floor_le hn)
  have hu := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((log (log N) - log C) / R))
  unfold blockLength
  constructor
  · nth_rw 1 [← exp_log hc]
    rw [← exp_add, ← le_log_iff_exp_le hp]
    linarith
  · nth_rw 1 [← exp_log hc]
    rw [← exp_add, ← exp_add, ← log_le_iff_le_exp hp]
    linarith

end
end Problem34
