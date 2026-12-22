module

public import Problem34.Largest
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Symmetry at a fixed row

In the zero-sum space with one coordinate fixed to zero, a nonzero invariant
subspace contains a nonzero coordinate difference. The transpositions fixing
the chosen row then supply all the differences needed to span the space.
-/

namespace Problem34
open Module Finset
variable {k : ℕ}

/-- The displacement space after the exponent in row i has been fixed. -/
def rowSpace (i : Fin k) : Submodule ℝ (Fin k → ℝ) where
  carrier := {x | x i = 0 ∧ ∑ j, x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨by simp [hx.1, hy.1], by simp [sum_add_distrib, hx.2, hy.2]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨by simp [hx.1], by simp [← mul_sum, hx.2]⟩

private def delta (a : Fin k) (j : Fin k) : ℝ := if j = a then 1 else 0

/-- A nonzero displacement cannot be constant away from the fixed row. -/
private theorem unequal_coords {i : Fin k} {x : Fin k → ℝ} (hx : x ∈ rowSpace i)
    (hne : x ≠ 0) : ∃ a b, a ≠ i ∧ b ≠ i ∧ x a ≠ x b := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  change x a ≠ 0 at ha
  have hai : a ≠ i := fun e => ha (e ▸ hx.1)
  by_contra! h
  have h₁ : ∑ j ∈ univ.erase i, x j = 0 := by
    rw [sum_erase_eq_sub (mem_univ i), hx.2, hx.1, sub_zero]
  have h₂ : ∑ j ∈ univ.erase i, x j = ∑ _j ∈ univ.erase i, x a :=
    sum_congr rfl fun j hj => (h a j hai (mem_erase.mp hj).1).symm
  have hc : 0 < (univ.erase i).card := card_pos.mpr ⟨a, mem_erase.mpr ⟨hai, mem_univ _⟩⟩
  rw [h₂, sum_const, nsmul_eq_mul] at h₁
  exact mul_ne_zero (by positivity) ha h₁

/-- A transposition extracts a scaled coordinate difference. -/
private theorem sub_swap {x : Fin k → ℝ} {a b : Fin k} (h : x a ≠ x b) :
    (x a - x b)⁻¹ • (x - x ∘ Equiv.swap a b) = delta a - delta b := by
  have hab : a ≠ b := fun he => h (congrArg x he)
  funext j
  by_cases hja : j = a
  · subst j
    simp [delta, hab, sub_ne_zero.mpr h]
  by_cases hjb : j = b
  · subst j
    simp [delta, hab.symm]
    rw [← neg_sub (x a), mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr h)]
  simp [delta, Equiv.swap_apply_of_ne_of_ne hja hjb, hja, hjb]

/-- A second transposition gives any difference with the same first index. -/
private theorem delta_swap (a b t : Fin k) (hab : a ≠ b) (hat : a ≠ t) :
    (delta a - delta b) ∘ Equiv.swap b t = delta a - delta t := by
  funext j
  have h₁ : Equiv.swap b t j = a ↔ j = a := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hab hat]
  have h₂ : Equiv.swap b t j = b ↔ j = t := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  simp [delta, h₁, h₂]

/-- There is no intermediate subspace invariant under all swaps fixing i. -/
theorem invariant_rowSpace {i : Fin k} {U : Submodule ℝ (Fin k → ℝ)}
    (hu : U ≤ rowSpace i)
    (hs : ∀ a b : Fin k, a ≠ i → b ≠ i → ∀ x ∈ U, x ∘ Equiv.swap a b ∈ U) :
    U = ⊥ ∨ U = rowSpace i := by
  by_cases hz : U = ⊥
  · exact Or.inl hz
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨a, b, ha, hb, hab⟩ := unequal_coords (hu hx) hne
  have hd : delta a - delta b ∈ U := by
    rw [← sub_swap hab]
    exact U.smul_mem _ (U.sub_mem hx (hs a b ha hb _ hx))
  right
  apply le_antisymm hu
  intro y hy
  have hmem (t : Fin k) : y t • (delta t - delta a) ∈ U := by
    by_cases hti : t = i
    · simp [hti, hy.1]
    by_cases hta : t = a
    · simp [hta]
    apply U.smul_mem
    rw [← neg_sub, ← delta_swap a b t (fun e => hab (congrArg x e)) (Ne.symm hta)]
    exact U.neg_mem (hs b t hb hti _ hd)
  have hid : (∑ t, y t • (delta t - delta a)) = y := by
    simp_rw [smul_sub, sum_sub_distrib, ← Finset.sum_smul, hy.2, zero_smul, sub_zero]
    funext j
    simp [Finset.sum_apply, delta]
  rw [← hid]
  exact U.sum_mem fun t _ => hmem t

end Problem34
