module

public import Problem34.Regular

@[expose] public section

/-!
# The two-prime sum at a fixed exponent

The first prime costs a single window even when the second exponent is large.
For a regular second exponent its logarithm has bounded diameter by subtraction
of the two constraints. The coefficient left after subtraction is at least one.
-/

open Finset Real
namespace Problem34
noncomputable section
open scoped Classical

private def fits (k q : ℕ) (B X T C L : ℝ) (p r j : ℕ) :=
  InBand k q X T (C + primeCost k q B p 1 + primeCost k q B r j)
    (L + log p + j * log r)

private def eligible (k q : ℕ) (B X T C L : ℝ) (P : Finset ℕ) (j : ℕ) :=
  P.filter fun r => ∃ p ∈ P, fits k q B X T C L p r j

/-- Summing the first marked prime leaves a single window factor. -/
private theorem sum_first {k q : ℕ} (hk : 0 < k) {B T : ℝ} (hB : 0 ≤ B)
    (hT : 0 ≤ T) (X C L : ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (j : ℕ) :
    (∑ p ∈ P, ∑ r ∈ P, markPair k q B X T C L p r j) ≤
    windowFactor k q B T * (j * ∑ r ∈ eligible k q B X T C L P j,
      log r * exp (-primeCost k q B r j)) := by
  rw [sum_comm, mul_sum, mul_sum, eligible, sum_filter]
  refine sum_le_sum fun r hr => ?_
  let S := P.filter fun p => fits k q B X T C L p r j
  have heq : (∑ p ∈ P, markPair k q B X T C L p r j) =
      (∑ p ∈ S, log p * exp (-primeCost k q B p 1)) *
        (j * log r * exp (-primeCost k q B r j)) := by
    unfold S
    rw [sum_mul, sum_filter]
    rfl
  rw [heq]
  split
  · have hl := log_nonneg (by exact_mod_cast (hP r hr).pos : (1 : ℝ) ≤ r)
    rw [← mul_assoc (j : ℝ) (log r)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine regular_window hk le_rfl (by omega) hB hT (fun p hp => hP p (mem_filter.mp hp).1) ?_
    intro p hp s hs
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hs, hs'⟩ := mem_filter.mp hs
    have hD : 0 ≤ costError k q B := by unfold costError; positivity
    linarith [hp'.2.1, hs'.1,
      (regular_cost hk (hP p hp).pos le_rfl (Nat.le_add_left 1 q) hB).1,
      (regular_cost hk (hP s hs).pos le_rfl (Nat.le_add_left 1 q) hB).2]
  · rename_i hn
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      hn ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    simp [he]

/-- Bound the pair sum for any exponent by its full second-prime weight. -/
theorem markPair_sum_le {k q : ℕ} (hk : 0 < k) {B T : ℝ} (hB : 0 ≤ B)
    (hT : 0 ≤ T) (X C L : ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (j : ℕ) :
    (∑ p ∈ P, ∑ r ∈ P, markPair k q B X T C L p r j) ≤
    windowFactor k q B T * (j * ∑ r ∈ P, log r * exp (-primeCost k q B r j)) := by
  apply (sum_first (q := q) hk hB hT X C L hP j).trans
  apply mul_le_mul_of_nonneg_left _ (windowFactor_nonneg _ _ hB hT)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ => ?_
  exact mul_nonneg (log_nonneg (by exact_mod_cast (hP r hr).pos)) (exp_pos _).le

/-- For a regular exponent both marked primes lie in short logarithmic intervals. -/
theorem regular_pair_sum_le {k q : ℕ} (hk : 0 < k) {B T : ℝ} (hB : 0 ≤ B)
    (hT : 0 ≤ T) (X C L : ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {j : ℕ}
    (hj : 2 ≤ j) (hj' : j ≤ q + 1) :
    (∑ p ∈ P, ∑ r ∈ P, markPair k q B X T C L p r j) ≤
    windowFactor k q B T * (j * windowFactor k q B T) := by
  apply (sum_first (q := q) hk hB hT X C L hP j).trans
  apply mul_le_mul_of_nonneg_left _ (windowFactor_nonneg _ _ hB hT)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine regular_window hk (by omega) hj' hB hT (fun r hr => hP r (mem_filter.mp hr).1) ?_
  intro r hr s hs
  obtain ⟨hr, p, hp, hpr⟩ := mem_filter.mp hr
  obtain ⟨hs, t, ht, hts⟩ := mem_filter.mp hs
  have h₁ := regular_cost hk (hP p hp).pos le_rfl (Nat.le_add_left 1 q) hB
  have h₂ := regular_cost hk (hP t ht).pos le_rfl (Nat.le_add_left 1 q) hB
  have h₃ := regular_cost hk (hP r hr).pos (by omega) hj' hB
  have h₄ := regular_cost hk (hP s hs).pos (by omega) hj' hB
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  by_cases h : log s ≤ log r
  · linarith [hpr.1, hpr.2.2.2, hts.2.1, hts.2.2.1,
      mul_le_mul_of_nonneg_right hjr (sub_nonneg.mpr h)]
  · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (by unfold costError; positivity)

end
end Problem34
