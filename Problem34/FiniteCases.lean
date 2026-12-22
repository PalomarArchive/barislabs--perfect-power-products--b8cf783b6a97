module

public import Problem34.FiniteRows80
public import Problem34.FiniteRows145
public import Problem34.FiniteRows210
public import Problem34.FiniteRows275
public import Problem34.FiniteRows337
public import Problem34.FiniteRows399

@[expose] public section

open Finset

namespace Problem34

/-- All factor counts in the finite least-gap range pass the rational certificate. -/
theorem finiteGapCheck_all {k q : ℕ} (hq : q ∈ Icc 2 399)
    (hk : k ∈ Icc (finiteGapFirst q) (341 * q / 100)) : finiteGapCheck k q = true := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hq
  by_cases h₁ : q ≤ 80
  · exact finiteGapCheck_of_rows finiteRowsCheck_2_80 hlo h₁ hk
  by_cases h₂ : q ≤ 145
  · exact finiteGapCheck_of_rows finiteRowsCheck_81_145 (by omega) h₂ hk
  by_cases h₃ : q ≤ 210
  · exact finiteGapCheck_of_rows finiteRowsCheck_146_210 (by omega) h₃ hk
  by_cases h₄ : q ≤ 275
  · exact finiteGapCheck_of_rows finiteRowsCheck_211_275 (by omega) h₄ hk
  by_cases h₅ : q ≤ 337
  · exact finiteGapCheck_of_rows finiteRowsCheck_276_337 (by omega) h₅ hk
  exact finiteGapCheck_of_rows finiteRowsCheck_338_399 (by omega) hhi hk

end Problem34
