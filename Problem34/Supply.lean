module

public import Problem34.BlockBudget
public import Problem34.BlockLength

@[expose] public section

/-!
# A supply of small-prime samples

Use the same family for counting forbidden tuples and bounding collisions.
The total mass grows exponentially with the number of blocks.
-/

namespace Problem34
open Real Finset
open scoped Classical

variable {m : ℕ} {S : Type} [Fintype S]

/-- Properties used in the construction and in the overlap estimate. -/
structure SampleSupply (M R : ℝ) (N : ℕ) (A : Finset (Fin m × S → ℕ)) : Prop where
  prime : ∀ p ∈ A, ∀ x, Nat.Prime (p x)
  inj : ∀ p ∈ A, Function.Injective p
  small : ∀ p ∈ A, (∏ x, (p x : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ)
  same : ∀ p ∈ A, ∀ r ∈ A, ∀ x y, p x = r y → x.1 = y.1
  large : ∀ p ∈ A, ∀ x, exp ((x.1.val + 1 : ℝ) * R) ≤ log (p x)
  resample : ∀ x, ∀ p ∈ A, 1 ≤ ∑ r ∈ A with agreeOff {x} p r, 1 / (r x : ℝ)
  mass : (M ^ Fintype.card S) ^ m ≤ ∑ p ∈ A, reciprocalWeight p

/-- A simultaneous choice for every admissible number of blocks. -/
theorem exists_sampleSupply (S : Type) [Fintype S] {H : ℝ} (hH : 1 ≤ H)
    (hstrip : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |(∑ p ∈ primeStrip a b, 1 / (p : ℝ)) - (b - a)| ≤ H)
    {M : ℝ} (hm : 1 ≤ M) {N : ℕ} (hn : 0 < N) {R : ℝ} (hr : R = M + (H + 1))
    (hb : blockBudget (Fintype.card S) R * exp (m * R) ≤ log N) :
    ∃ A : Finset (Fin m × S → ℕ), SampleSupply M R N A := by
  have hr' : 1 ≤ R := by linarith
  let P : Fin m → Finset ℕ := blockPrimes (Fintype.card S) R
  have hd : ∀ i j, ∀ t ∈ P i, t ∈ P j → i = j :=
    blockPrimes_disjoint _ (zero_le_one.trans hr')
  have hs : ∀ i, ∀ D : Finset ℕ, D.card ≤ Fintype.card S →
      M ≤ ∑ t ∈ P i \ D, 1 / (t : ℝ) := by
    unfold P
    rw [hr]
    exact blockPrimes_mass hH hstrip hm _
  refine ⟨smallSamples S P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp x => (mem_primeStrip.mp ((mem_smallSamples.mp hp).1 x)).1
  · exact fun p hp => (mem_smallSamples.mp hp).2
  · exact fun p hp => blockPrimes_product hn hr' hb (mem_smallSamples.mp hp).1
  · intro p hp r hrr x y he
    exact hd _ _ _ ((mem_smallSamples.mp hp).1 x) (he.symm ▸ (mem_smallSamples.mp hrr).1 y)
  · intro p hp x
    apply le_trans _ (mem_primeStrip.mp ((mem_smallSamples.mp hp).1 x)).2.1.le
    exact exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))
  · exact smallSamples_resample P hd (fun i D h => hm.trans (hs i D h))
  · exact smallSamples_mass P (zero_le_one.trans hm) hd hs

end Problem34
