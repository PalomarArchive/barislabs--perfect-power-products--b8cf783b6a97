module

public import Problem34.PrimeStrip
public import Problem34.Overlap
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Distinct prime samples in separate blocks

Each slot can be changed after excluding the primes used in its own block.
The total reciprocal mass factors into independent lower bounds by block.
-/

namespace Problem34
open Real Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {S : Type} [Fintype S]

/-- All injective choices of one prime per slot. -/
def smallSamples (S : Type) [Fintype S] (P : Fin m → Finset ℕ) :=
  (Fintype.piFinset fun x : Fin m × S => P x.1).filter Function.Injective

/-- Membership in the full sample family. -/
theorem mem_smallSamples {P : Fin m → Finset ℕ} {p : Fin m × S → ℕ} :
    p ∈ smallSamples S P ↔ (∀ x, p x ∈ P x.1) ∧ Function.Injective p := by
  simp [smallSamples, Fintype.mem_piFinset]

/-- A lower bound from sampling independently inside the disjoint blocks. -/
theorem smallSamples_mass (P : Fin m → Finset ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hd : ∀ i j, ∀ t ∈ P i, t ∈ P j → i = j)
    (hs : ∀ i, ∀ D : Finset ℕ, D.card ≤ Fintype.card S →
      M ≤ ∑ t ∈ P i \ D, 1 / (t : ℝ)) :
    (M ^ Fintype.card S) ^ m ≤ ∑ p ∈ smallSamples S P, reciprocalWeight p := by
  choose E he hw using fun i =>
    exists_distinct_samples (fun _ : S => P i) (fun _ t => 1 / (t : ℝ))
      (fun _ => M) (by intros; positivity) (fun _ => hm) (fun _ D h => hs i D h.le)
  let U := Fintype.piFinset E
  let f := fun u : Fin m → S → ℕ => fun x : Fin m × S => u x.1 x.2
  have hsub : U.image f ⊆ smallSamples S P := by
    refine image_subset_iff.mpr fun u hu => ?_
    have h (i) := he i (u i) (Fintype.mem_piFinset.mp hu i)
    apply mem_smallSamples.mpr
    refine ⟨fun x => (h x.1).1 x.2, ?_⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    change u i a = u j b at hab
    have hij := hd i j _ ((h i).1 a) (hab.symm ▸ (h j).1 b)
    subst j
    rw [(h i).2 hab]
  calc
    _ = ∏ _ : Fin m, ∏ _ : S, M := by simp
    _ ≤ ∏ i, ∑ u ∈ E i, ∏ a, 1 / (u a : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => hm) fun i _ => hw i
    _ = ∑ p ∈ U.image f, reciprocalWeight p := by
      rw [prod_univ_sum, sum_image]
      · refine sum_congr rfl fun u _ => ?_
        rw [reciprocalWeight, sampleWeight, Fintype.prod_prod_type]
      · exact Function.uncurry_injective.injOn
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      prod_nonneg fun _ _ => by positivity

/-- Resampling a single slot costs at most one block of exclusions. -/
theorem smallSamples_resample (P : Fin m → Finset ℕ)
    (hd : ∀ i j, ∀ t ∈ P i, t ∈ P j → i = j)
    (hs : ∀ i, ∀ D : Finset ℕ, D.card ≤ Fintype.card S →
      1 ≤ ∑ t ∈ P i \ D, 1 / (t : ℝ))
    (x : Fin m × S) (p : Fin m × S → ℕ) (hp : p ∈ smallSamples S P) :
    1 ≤ ∑ r ∈ smallSamples S P with agreeOff {x} p r, 1 / (r x : ℝ) := by
  obtain ⟨ha, hinj⟩ := mem_smallSamples.mp hp
  let D := univ.image fun s => p (x.1, s)
  let F := fun t => Function.update p x t
  have hsub : (P x.1 \ D).image F ⊆ {r ∈ smallSamples S P | agreeOff {x} p r} := by
    refine image_subset_iff.mpr fun t ht => ?_
    obtain ⟨ht, hnot⟩ := mem_sdiff.mp ht
    have hne (y) : t ≠ p y := by
      intro h
      have he := hd _ _ _ ht (h.symm ▸ ha y)
      exact hnot (mem_image.mpr ⟨y.2, mem_univ _, by rw [he, Prod.mk.eta, h]⟩)
    refine mem_filter.mpr ⟨mem_smallSamples.mpr ⟨?_, ?_⟩, ?_⟩
    · intro y
      by_cases hy : y = x
      · simpa [F, hy] using ht
      simpa [F, hy] using ha y
    · intro y z he
      by_cases hy : y = x <;> by_cases hz : z = x
      · exact hy.trans hz.symm
      · exact (hne z (by simpa [F, hy, hz] using he)).elim
      · exact (hne y (by simpa [F, hy, hz] using he.symm)).elim
      exact hinj (by simpa [F, hy, hz] using he)
    · intro y hy
      have hy' : y ≠ x := by simpa using hy
      simp [F, hy']
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image (Function.update_injective p x).injOn]
  simpa [F] using hs x.1 D (card_image_le.trans (le_of_eq card_univ))

end
end Problem34
