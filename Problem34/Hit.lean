module

public import Problem34.Cost

@[expose] public section

/-!
# A hitting set for the small-deficit side

Choose a row with cost at most `k/d` times its logarithm. Summing the column
bounds and averaging over rows works even for the all-ones tuple.
-/

open Finset Real
namespace Problem34

/-- Cost of an exponent vector on the specified set of primes. -/
noncomputable def vectorCost (k q : ℕ) (B : ℝ) (P : Finset ℕ) (e : ℕ → ℕ) :=
  ∑ p ∈ P, primeCost k q B p (e p)

/-- Logarithm of the integer encoded by an exponent vector. -/
noncomputable def vectorLog (P : Finset ℕ) (e : ℕ → ℕ) :=
  ∑ p ∈ P, (e p : ℝ) * log p

/-- An integer is encoded exactly whenever the prime list contains its prime factors. -/
theorem vectorLog_factorization {a : ℕ} (ha : a ≠ 0) {P : Finset ℕ}
    (hs : a.primeFactors ⊆ P) (hp : ∀ p ∈ P, 0 < p) :
    vectorLog P a.factorization = log a := by
  rw [← Nat.support_factorization] at hs
  have h := Nat.prod_factorization_pow_eq_self ha
  rw [Finsupp.prod_of_support_subset _ hs _ (by simp)] at h
  have h' := congrArg (fun x : ℕ => log (x : ℝ)) h
  push_cast at h'
  rw [Real.log_prod (fun p hpm => pow_ne_zero _ (by exact_mod_cast (hp p hpm).ne'))] at h'
  simpa only [vectorLog, Real.log_pow] using h'

/-- Each perfect-power tuple has at least one row with cost at most k/d times its log. -/
theorem exists_low_cost {k q : ℕ} (hk : 0 < k) (hq : q ≤ k) (B : ℝ) {P : Finset ℕ}
    (hp : ∀ p ∈ P, 0 < p) {a : Fin k → ℕ} (ha : ∀ i, a i ≠ 0)
    {x : ℕ} (hx : ∏ i, a i = x ^ (k + q)) :
    ∃ i, (k + q : ℕ) * vectorCost k q B P (a i).factorization ≤
      (k : ℝ) * vectorLog P (a i).factorization := by
  have hcol (p : ℕ) (hpm : p ∈ P) :
      ∑ i, (↑(k + q) : ℝ) * primeCost k q B p ((a i).factorization p) ≤
      ∑ i, (k : ℝ) * ((↑((a i).factorization p) : ℝ) * log p) := by
    have h : ∑ i, (a i).factorization p = (k + q) * x.factorization p := by
      rw [← Nat.factorization_prod_apply (fun i _ => ha i), hx, Nat.factorization_pow]
      simp
    have h' := sum_primeCost_le hk hq (hp p hpm) B _ h
    have he : (∑ i, (↑((a i).factorization p) : ℝ)) =
        (↑(k + q) : ℝ) * x.factorization p := by exact_mod_cast h
    rw [← mul_sum, ← mul_sum, ← sum_mul, he]
    linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (k + q))]
  have hsum := sum_le_sum hcol
  rw [sum_comm, sum_comm (s := P) (t := univ)] at hsum
  simpa only [vectorCost, vectorLog, mul_sum, mem_univ, true_and] using
    exists_le_of_sum_le ⟨⟨0, hk⟩, mem_univ _⟩ hsum

/-- All rows satisfying the cost test in the ambient interval. -/
noncomputable def lowCostSet (k q : ℕ) (B : ℝ) (P : Finset ℕ) (n : ℕ) :=
  (Icc 1 n).filter fun a => (k + q : ℕ) * vectorCost k q B P a.factorization ≤
    (k : ℝ) * vectorLog P a.factorization

/-- The same cost test bounds both deletion counts for every n. -/
theorem deletionCount_le_lowCostSet (kind : TupleKind) {k q : ℕ} (hk : 0 < k)
    (hq : q ≤ k) (B : ℝ) {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) (n : ℕ) :
    deletionCount kind k (k + q) n hk ≤ (lowCostSet k q B P n).card := by
  refine deletionCount_le_of_hits hk (filter_subset _ _) ?_
  intro a ha hbad
  obtain ⟨x, hx⟩ := hbad.1
  obtain ⟨i, hi⟩ := exists_low_cost hk hq B hp
    (fun i => Nat.ne_of_gt (mem_Icc.mp (ha i)).1) hx
  exact ⟨i, mem_filter.mpr ⟨ha i, hi⟩⟩

end Problem34
