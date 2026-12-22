module

public import Problem34.FiniteSoundness
public import Problem34.TailWitness
public import Problem34.PatternShift

@[expose] public section

/-! The least positive gap has a witness by the finite or tail estimate.
Extending that witness proves the entropy conditions at every larger gap. -/

open Finset

namespace Problem34

/-- The least-gap reduction combines the finite checks with the analytic tail. -/
theorem exists_symmetric_entropy_witness_of_checks
    (hfinite : ∀ k q : ℕ, q ∈ Icc 2 399 → k ∈ Icc (finiteGapFirst q) (341 * q / 100) →
      finiteGapCheck k q = true) {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hgt : 2 < threshold k q) : ∃ P : WitnessPattern k q → ℝ, IsEntropyWitness P := by
  obtain ⟨r, hrq, hr, hrgt, hmin⟩ := exists_minimal_positive_gap hq hgt
  obtain ⟨hr₂, hrk, hprev⟩ := minimal_positive_gap_bounds hk hr hrgt hmin
  obtain ⟨hkr, hsharp⟩ := minimal_positive_gap_numeric_bounds hk hrgt hmin
  have hex : ∃ P : WitnessPattern k r → ℝ, IsEntropyWitness P := by
    by_cases hsmall : r < 400
    · have hfirst : finiteGapFirst r ≤ k := by
        unfold finiteGapFirst
        split_ifs with h₂ h₅
        · exact hk
        · have h := hprev (by omega)
          omega
        · have hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr (by
            have h := hsharp (by omega)
            omega : 17 * (r - 1) < k * 5)
          exact Nat.succ_le_of_lt hi
      have hlast : k ≤ 341 * r / 100 := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by omega)
      have hc := hfinite k r (mem_Icc.mpr ⟨hr₂, by omega⟩) (mem_Icc.mpr ⟨hfirst, hlast⟩)
      exact entropyWitness_of_finiteGapCheck hk hr₂ hrk hrgt hc
    · exact entropyWitness_of_large_minimal_gap hk (by omega) hrgt hmin
  obtain ⟨P, hP⟩ := hex
  exact entropyWitness_extend (by omega) hrq hP

end Problem34
