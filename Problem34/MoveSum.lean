module

public import Problem34.MoveRecord
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Summing the costs of all relabellings

For one record the possible block permutations inject into the product of
their pattern groups. Each recorded slot contributes an exponential penalty.
The score bound absorbs every group factor. There are only polynomially many
records because their lengths are bounded by the number of rows.
-/

open Finset Real Module
namespace Problem34
open scoped Classical

variable {S : Type*} [Fintype S] {m k : ℕ}

/-- Bound a family of permutations preserving given classes in each block. -/
private theorem group_card_bound (c : S → Fin k → ℝ)
    (V : Fin m → Submodule ℝ (Fin k → ℝ)) (A : Finset (Relabelling m S))
    (h : ∀ σ ∈ A, ∀ b, σ b ∈ patternGroup c (V b)) :
    (A.card : ℝ) ≤ ∏ b, (Nat.card (patternGroup c (V b)) : ℝ) := by
  let f : A → ∀ b, patternGroup c (V b) := fun σ b => ⟨σ.val b, h _ σ.property b⟩
  have hinj : Function.Injective f := fun _ _ he =>
    Subtype.ext (funext fun b => congrArg Subtype.val (congrFun he b))
  have hc := Nat.card_le_card_of_injective f hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_pi] at hc ⊢
  exact_mod_cast hc

/-- A single code costs at most one score factor for each block. -/
private theorem same_code_bound (c : S → Fin k → ℝ) {R D : ℝ} (hr : 0 ≤ R)
    (A : Finset (Relabelling m S)) (I : Relabelling m S → Finset (Fin m × S))
    (V : Fin m → Submodule ℝ (Fin k → ℝ))
    (hg : ∀ σ ∈ A, ∀ b, σ b ∈ patternGroup c (V b))
    (hH : ∀ σ ∈ A, (∑ b, finrank ℝ (V b)) ≤ moveHeight (I σ))
    (hD : ∀ b, patternScore c R (V b) ≤ D) :
    ∑ σ ∈ A, exp (-R * moveHeight (I σ)) ≤ D ^ m := by
  calc
    _ ≤ ∑ _σ ∈ A, exp (-R * (∑ b, finrank ℝ (V b) : ℕ)) := by
      exact sum_le_sum fun σ hσ => exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hH σ hσ)) (neg_nonpos.mpr hr))
    _ ≤ (∏ b, (Nat.card (patternGroup c (V b)) : ℝ)) *
        exp (-R * (∑ b, finrank ℝ (V b) : ℕ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (group_card_bound c V A hg) (exp_pos _).le
    _ = ∏ b, patternScore c R (V b) := by
      rw [Nat.cast_sum, mul_sum, Real.exp_sum, ← prod_mul_distrib]
      rfl
    _ ≤ ∏ _b : Fin m, D := Finset.prod_le_prod₀ (fun b _ => (patternScore_pos c R (V b)).le)
      (fun b _ => hD b)
    _ = _ := by simp

/-- After summing over records, only a polynomial factor remains besides the score. -/
theorem move_cost_sum_le (c : S → Fin k → ℝ) {R D : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ D)
    (i : Fin k) (hs : ∀ V ≤ rowSpace i, patternScore c R V ≤ D)
    (A : Finset (Relabelling m S)) (I : Relabelling m S → Finset (Fin m × S))
    (ha : ∀ σ ∈ A, ∀ x, displacement c σ x ∈ rowSpace i)
    (hi : ∀ σ ∈ A, IsMoveRecord c σ (I σ)) :
    ∑ σ ∈ A, exp (-R * moveHeight (I σ)) ≤
      (↑((k + 1) * (m * (Fintype.card S * Fintype.card S) + 1) ^ k) : ℝ) * D ^ m := by
  let code := fun σ => moveCode σ (I σ)
  have hc : (A.image code).card ≤ (k + 1) * (m * (Fintype.card S * Fintype.card S) + 1) ^ k := by
    have hsub : A.image code ⊆ univ.powerset.filter (fun T => T.card ≤ k) := by
      refine image_subset_iff.mpr fun σ hσ => ?_
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), card_image_le.trans (hi σ hσ).1⟩
    simpa using (card_le_card hsub).trans (card_small_subsets k)
  rw [← sum_fiberwise_of_maps_to (show ∀ σ ∈ A, code σ ∈ A.image code from
    fun σ hσ => mem_image_of_mem _ hσ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg hd m))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun T hT => ?_
  apply same_code_bound c hr _ I (moveSpace c T)
  · intro σ hσ
    obtain ⟨hσ, he⟩ := mem_filter.mp hσ
    rw [← he]
    exact (hi σ hσ).2.2
  · intro σ hσ
    rw [← (mem_filter.mp hσ).2]
    exact moveSpace_dimension_le c σ (I σ)
  · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hT
    exact fun b => hs _ (moveSpace_le_rowSpace (ha σ hσ) (I σ) b)

end Problem34
