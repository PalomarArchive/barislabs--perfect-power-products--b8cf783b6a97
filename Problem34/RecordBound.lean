module

public import Problem34.Greedy
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bounding the marked prime logs uniformly

All displacements lie in a fixed finite set. For each possible recorded
displacement and subset of the other ones, fix a functional which separates
them whenever possible. A bound on the whole sum then bounds each coefficient
at a recorded slot, independently of the number of blocks.
-/

namespace Problem34
open Finset Submodule
open scoped Classical
noncomputable section

variable {k : ℕ}

private def unitCoord (i j : Fin k) : ℝ := if j = i then 1 else 0

private def dualSize (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) := ∑ i, |f (unitCoord i)|

/-- Bound a linear form by its coordinate values and the maximum coordinate size. -/
private theorem dual_bound (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) {x : Fin k → ℝ}
    {B : ℝ} (hx : ∀ i, |x i| ≤ B) : |f x| ≤ B * dualSize f := by
  have h : (∑ i, x i • unitCoord i) = x := by
    funext j
    simp [Finset.sum_apply, unitCoord]
  have he : f x = ∑ i, x i * f (unitCoord i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg f h).symm
  rw [he, dualSize, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

/-- Choose a form giving the desired coefficient when separation is possible. -/
private theorem separating_form (T : Finset (Fin k → ℝ)) (z : Fin k → ℝ) :
    ∃ f : (Fin k → ℝ) →ₗ[ℝ] ℝ, z ∉ span ℝ (T : Set (Fin k → ℝ)) →
      f z = 1 ∧ ∀ y ∈ T, f y = 0 := by
  by_cases hz : z ∈ span ℝ (T : Set (Fin k → ℝ))
  · exact ⟨0, fun h => (h hz).elim⟩
  obtain ⟨g, hg, hgz⟩ := LinearMap.exists_extend_of_notMem (K := ℝ) 0 hz (1 : ℝ)
  refine ⟨g, fun _ => ⟨hgz, fun y hy => ?_⟩⟩
  simpa using congr($hg ⟨y, subset_span hy⟩)

/-- Uniform coefficient bound for independent displacements from a finite list. -/
theorem exists_record_bound (F : Finset (Fin k → ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type*} {I : Finset ι} (v : ι → Fin k → ℝ)
      (_ : ∀ i ∈ I, v i ∈ F) (_ : LinearIndepOn ℝ v I) (a : ι → ℝ) {B : ℝ}
      (_ : 0 ≤ B) (_ : ∀ j, |∑ i ∈ I, a i * v i j| ≤ B), ∀ i ∈ I, |a i| ≤ B * K := by
  choose f hf using (separating_form (k := k))
  let K := ∑ T ∈ F.powerset, ∑ z ∈ F, dualSize (f T z)
  have hpos (T z) : 0 ≤ dualSize (f T z) := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K, sum_nonneg fun _ _ => sum_nonneg fun _ _ => hpos _ _, ?_⟩
  intro ι I v hv hlin a B hb hsum i hi
  let T := (I.erase i).image v
  have hT : T ∈ F.powerset :=
    mem_powerset.mpr (image_subset_iff.mpr fun j hj => hv j (mem_erase.mp hj).2)
  have hnot : v i ∉ span ℝ (T : Set (Fin k → ℝ)) := by
    simpa [T, coe_erase] using hlin.notMem_span hi
  let g := f T (v i)
  obtain ⟨hg, hzero⟩ := hf T (v i) hnot
  have hk : dualSize g ≤ K := by
    exact (single_le_sum (f := fun z => dualSize (f T z)) (fun _ _ => hpos _ _)
      (hv i hi)).trans (single_le_sum (f := fun T => ∑ z ∈ F, dualSize (f T z))
        (fun _ _ => sum_nonneg fun _ _ => hpos _ _) hT)
  let x := ∑ j ∈ I, a j • v j
  have hfx : g x = a i := by
    unfold x
    rw [map_sum, sum_eq_single_of_mem i hi]
    · simp [g, hg]
    · intro j hj hji
      have hz : g (v j) = 0 := hzero _ (mem_image_of_mem v (mem_erase.mpr ⟨hji, hj⟩))
      simp [hz]
  rw [← hfx]
  apply le_trans _ (mul_le_mul_of_nonneg_left hk hb)
  exact dual_bound g (by simpa [x, Finset.sum_apply] using hsum)

end
end Problem34
