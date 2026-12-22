module

public import Problem34.RowSpace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Only the zero and full displacement spaces are needed

Suppose that swapping any two rows can be realised by relabelling the slots.
Conjugation by that relabelling preserves permutation counts. Hence the largest
maximiser is invariant, so one of the two endpoint spaces maximises the score.
-/

open Module
namespace Problem34

variable {S E : Type*} [Finite S] [AddCommGroup E] [Module ℝ E]

/-- A symmetry of the pattern list cannot decrease the score under transport. -/
theorem patternScore_le_map (c : S → E) (R : ℝ) (U : Submodule ℝ E) (T : E ≃ₗ[ℝ] E)
    (τ : Equiv.Perm S) (hc : ∀ s, c (τ s) = T (c s)) :
    patternScore c R U ≤ patternScore c R (U.map T.toLinearMap) := by
  let V := U.map T.toLinearMap
  have h (σ : patternGroup c U) : τ.permCongr σ.val ∈ patternGroup c V := by
    intro s
    obtain ⟨t, rfl⟩ := τ.surjective s
    have he : (τ.permCongr σ.val) (τ t) = τ (σ.val t) := by simp
    rw [he, hc, hc, ← map_sub]
    exact Submodule.mem_map_of_mem (σ.property t)
  let f : patternGroup c U → patternGroup c V := fun σ => ⟨_, h σ⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (τ.permCongr.injective (congrArg Subtype.val he))
  unfold patternScore
  rw [T.finrank_map_eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf))
    (Real.exp_pos _).le

variable {k : ℕ}

/-- Symmetrically labelled slots give a uniform bound using just two scores. -/
theorem patternScore_le_endpoints (c : S → Fin k → ℝ) (R : ℝ)
    (hc : ∀ a b : Fin k, ∃ τ : Equiv.Perm S, ∀ s, c (τ s) = c s ∘ Equiv.swap a b)
    (i : Fin k) (V : Submodule ℝ (Fin k → ℝ)) (hv : V ≤ rowSpace i) :
    patternScore c R V ≤ max (patternScore c R ⊥) (patternScore c R (rowSpace i)) := by
  obtain ⟨U, hu, hmax, htop⟩ := exists_largest_patternScore c R (rowSpace i)
  apply (hmax V hv).trans
  have hswap (a b : Fin k) (ha : a ≠ i) (hb : b ≠ i) (x : Fin k → ℝ) (hx : x ∈ U) :
      x ∘ Equiv.swap a b ∈ U := by
    obtain ⟨τ, hτ⟩ := hc a b
    let T := LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (Equiv.swap a b)
    have hle : U.map T.toLinearMap ≤ rowSpace i := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
      have h := hu hy
      change y (Equiv.swap a b i) = 0 ∧ ∑ j, y (Equiv.swap a b j) = 0
      rw [Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm, Equiv.sum_comp]
      exact h
    apply htop _ hle (patternScore_le_map c R U T τ hτ)
    exact ⟨x, hx, rfl⟩
  rcases invariant_rowSpace hu hswap with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Imposing the fixed row and the zero sum costs at most two dimensions. -/
theorem rowSpace_finrank_ge (i : Fin k) : k ≤ finrank ℝ (rowSpace i) + 2 := by
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x i, ∑ j, x j)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have hker : f.ker = rowSpace i := by
    ext x
    rw [LinearMap.mem_ker]
    change (x i, ∑ j, x j) = (0, 0) ↔ x i = 0 ∧ ∑ j, x j = 0
    exact Prod.mk.injEq .. |>.to_iff
  have h := f.finrank_range_add_finrank_ker
  have hle := f.range.finrank_le
  rw [hker, finrank_pi, Fintype.card_fin] at h
  simp only [finrank_prod, finrank_self] at hle
  omega

/-- The only costs to compare are full-pattern and fixed-row permutations. -/
theorem patternScore_bound (c : S → Fin k → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hc : ∀ a b : Fin k, ∃ τ : Equiv.Perm S, ∀ s, c (τ s) = c s ∘ Equiv.swap a b)
    (i : Fin k) (V : Submodule ℝ (Fin k → ℝ)) (hv : V ≤ rowSpace i) :
    patternScore c R V ≤ max (Nat.card (patternGroup c ⊥) : ℝ)
      (Nat.card (patternGroup c (rowSpace i)) * Real.exp (-R * (k - (2 : ℝ)))) := by
  refine (patternScore_le_endpoints c R hc i V hv).trans (max_le_max ?_ ?_)
  · simp [patternScore]
  · have hd : (k : ℝ) ≤ finrank ℝ (rowSpace i) + (2 : ℝ) := by
      exact_mod_cast rowSpace_finrank_ge i
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by linarith)))
      (Nat.cast_nonneg _)

end Problem34
