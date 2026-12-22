module

public import Problem34.Fibres

@[expose] public section

/-!
# A uniform bound for a symmetric block of slots

Lift every coordinate permutation to a relabelling of the slots. In particular
the maximal score bound applies to each row. It involves only the factorials of
the full and one-coordinate multiplicities.
-/

namespace Problem34
open scoped Classical
open Finset

variable {k q : ℕ}

/-- The total number of slots is the sum of all multiplicities. -/
theorem card_patternSlot (m : WitnessPattern k q → ℕ) :
    Fintype.card (PatternSlot m) = ∑ c, m c := by
  simp [PatternSlot, Fintype.card_sigma]

/-- Relabel slots by permuting pattern coordinates and retaining the within-pattern index. -/
def slotPerm (m : WitnessPattern k q → ℕ)
    (hm : ∀ σ : Equiv.Perm (Fin k), ∀ c, m (patternPerm σ c) = m c)
    (σ : Equiv.Perm (Fin k)) : Equiv.Perm (PatternSlot m) :=
  Equiv.sigmaCongr (patternPerm σ) fun c => finCongr (hm σ c).symm

/-- A relabelling sends row i to row σ(i). -/
theorem slotPerm_apply (m : WitnessPattern k q → ℕ)
    (hm : ∀ σ : Equiv.Perm (Fin k), ∀ c, m (patternPerm σ c) = m c)
    (σ : Equiv.Perm (Fin k)) (s : PatternSlot m) (i : Fin k) :
    slotVector m (slotPerm m hm σ s) (σ i) = slotVector m s i := by
  exact congrArg (fun j : Fin (q + 1) => ((j : ℕ) : ℝ)) (patternPerm_apply_coord σ s.1 i)

/-- A simultaneous bound for arbitrary displacement subspaces at a given row. -/
theorem slot_score_le (m : WitnessPattern k q → ℕ)
    (hm : ∀ σ : Equiv.Perm (Fin k), ∀ c, m (patternPerm σ c) = m c)
    {R : ℝ} (hr : 0 ≤ R) (i : Fin k)
    (V : Submodule ℝ (Fin k → ℝ)) (hv : V ≤ rowSpace i) :
    patternScore (slotVector m) R V ≤
      max (↑(∏ c, (m c).factorial) : ℝ)
        (↑(∏ j, (slotMarginal m i j).factorial) * Real.exp (-R * (k - (2 : ℝ)))) := by
  have hc (a b : Fin k) : ∃ τ : Equiv.Perm (PatternSlot m),
      ∀ s, slotVector m (τ s) = slotVector m s ∘ Equiv.swap a b := by
    refine ⟨slotPerm m hm (Equiv.swap a b), fun s => ?_⟩
    funext j
    simpa using slotPerm_apply m hm (Equiv.swap a b) s (Equiv.swap a b j)
  refine (patternScore_bound _ hr hc i V hv).trans (max_le_max ?_ ?_)
  · exact Nat.cast_le.mpr (card_patternGroup_bot m)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_patternGroup_row m i))
      (Real.exp_pos _).le

end Problem34
