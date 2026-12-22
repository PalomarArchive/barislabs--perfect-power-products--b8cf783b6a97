module

public import Problem34.EntropyWitness
public import Problem34.ThresholdBasic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! The truncated geometric distribution at a threshold minimiser has mean
`q/k` and entropy `log (threshold k q)`. -/

open Finset Real Set

namespace Problem34

/-- The `j`th truncated-geometric probability. -/
noncomputable def geometricMass (q : ℕ) (y : ℝ) (j : ℕ) : ℝ := y ^ j / geomSum q y

/-- The geometric normaliser is positive on the positive real axis. -/
theorem geomSum_pos (q : ℕ) {y : ℝ} (hy : 0 < y) : 0 < geomSum q y := by
  exact sum_pos (fun j _ => pow_pos hy j) Finset.nonempty_range_add_one

/-- Truncated-geometric masses sum to one. -/
theorem sum_geometricMass (q : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ j ∈ range (q + 1), geometricMass q y j = 1 := by
  unfold geometricMass
  rw [← sum_div, ← geomSum, div_self (geomSum_pos q hy).ne']

/-- The mean equation fixes the truncated-geometric mean. -/
theorem geometricMass_mean {k q : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y)
    (hmean : meanValue k q y = 0) :
    ∑ j ∈ range (q + 1), (j : ℝ) * geometricMass q y j = (q : ℝ) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (k : ℝ) * (∑ j ∈ range (q + 1), (j : ℝ) * y ^ j) = q * geomSum q y := by
    have h' : (k : ℝ) * (∑ j ∈ range (q + 1), (j : ℝ) * y ^ j) - q * geomSum q y =
        meanValue k q y := by
      unfold geomSum meanValue
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    linarith
  unfold geometricMass
  simp_rw [← mul_div_assoc, ← sum_div]
  apply (div_eq_div_iff (geomSum_pos q hy).ne' hk'.ne').mpr
  simpa [mul_comm] using he

/-- The entropy of the truncated-geometric law at a minimiser. -/
theorem finiteEntropy_geometricMass {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) (hm : thresholdValue k q y = threshold k q) :
    finiteEntropy (fun j : Fin (q + 1) => geometricMass q y j) = log (threshold k q) := by
  have hmean := mean_eq_of_threshold_minimizer hk hq hy hm
  have hs : 0 < geomSum q y := geomSum_pos q hy.1
  have hsplit (j : ℕ) : negMulLog (geometricMass q y j) =
      geometricMass q y j * (log (geomSum q y) - j * log y) := by
    rw [negMulLog]
    have he : log (geometricMass q y j) = (j : ℝ) * log y - log (geomSum q y) := by
      rw [geometricMass, log_div (pow_pos hy.1 _).ne' hs.ne', log_pow]
    rw [he]
    ring
  rw [finiteEntropy, Fin.sum_univ_eq_sum_range (fun j => negMulLog (geometricMass q y j))]
  simp_rw [hsplit, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_geometricMass q hy.1, one_mul]
  have hid : (∑ j ∈ range (q + 1), geometricMass q y j * ((j : ℝ) * log y)) =
      ((q : ℝ) / k) * log y := by
    rw [← geometricMass_mean (by omega : 0 < k) hy.1 hmean, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hid, ← hm, thresholdValue, log_mul hs.ne' (rpow_pos_of_pos hy.1 _).ne', log_rpow hy.1]
  ring

end Problem34
