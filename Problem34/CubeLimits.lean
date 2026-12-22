module

public import Problem34.CubeGrid
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! Summing the cube-slice limits and transferring from cubes to arbitrary indices. -/

namespace Problem34

open Finset Filter
open scoped BigOperators Topology

noncomputable section

private def sliceRatio (N t : ℕ) : ℝ :=
  if t = 0 then 0 else ((cubeSlice N t).card : ℝ) / (N : ℝ) ^ 2

def sliceLimit (t : ℕ) : ℝ :=
  3 * squarefreePairDensity / (2 * (t : ℝ) ^ 2)

/-- The common normalised limiting count for distinct and repeated cube pairs. -/
def cubePairLimit : ℝ := ∑' t, sliceLimit t

/-- The limiting series is a multiple of the inverse-square sum. -/
private theorem sliceLimit_summable : Summable sliceLimit := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  unfold sliceLimit
  simpa only [div_mul_eq_div_div, mul_one_div] using
    h.mul_left (3 * squarefreePairDensity / 2)

/-- The common limiting constant for cube pairs is strictly positive. -/
theorem cubePairLimit_pos : 0 < cubePairLimit := by
  refine sliceLimit_summable.tsum_pos (fun t => ?_) 1 ?_ <;>
    unfold sliceLimit <;> positivity [squarefreePairDensity_pos]

/-- The artificial zero term agrees with the limiting formula. -/
private theorem sliceRatio_tendsto (t : ℕ) :
    Tendsto (fun N => sliceRatio N t) atTop (𝓝 (sliceLimit t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [sliceRatio, sliceLimit]
  · simpa [sliceRatio, ht, sliceLimit] using tendsto_cubeSlice (Nat.pos_of_ne_zero ht)

/-- The summable majorant also bounds the zero term. -/
private theorem sliceRatio_norm_le (N t : ℕ) : ‖sliceRatio N t‖ ≤ 3 / (t : ℝ) ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [sliceRatio]
  · rw [sliceRatio, if_neg ht, Real.norm_of_nonneg (by positivity)]
    exact card_cubeSlice_div_sq_le (Nat.pos_of_ne_zero ht)

/-- Only positive cube factors at most the cube root contribute. -/
private theorem sum_sliceRatio (N : ℕ) :
    ∑' t, sliceRatio N t = ((cubeTriples (N ^ 3)).card : ℝ) / (N : ℝ) ^ 2 := by
  rw [tsum_eq_sum (s := Icc 1 N), card_cubeTriples_pow, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  · refine sum_congr rfl (fun t ht => ?_)
    have hne : t ≠ 0 := (Nat.zero_lt_of_lt (mem_Icc.mp ht).1).ne'
    simp [sliceRatio, hne, div_eq_mul_inv]
  · intro t ht
    rcases eq_or_ne t 0 with rfl | hne
    · simp [sliceRatio]
    have htN : N < t := by
      by_contra! htN
      exact ht (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, htN⟩)
    simp [sliceRatio, hne, cubeSlice_empty_of_lt htN]

/-- Dominated convergence sums the individual slice limits. -/
private theorem tendsto_larger_cubeClasses_powers :
    Tendsto (fun N : ℕ => ((cubeLargerSide (N ^ 3)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 cubePairLimit) := by
  have hbound := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left (3 : ℝ)
  have hbound' : Summable (fun t : ℕ => 3 / (t : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv, one_mul] using hbound
  have h := tendsto_tsum_of_dominated_convergence hbound' sliceRatio_tendsto
    (Filter.Eventually.of_forall sliceRatio_norm_le)
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  change _ = ((cubeLargerSide (N ^ 3)).card : ℝ) / (N : ℝ) ^ 2
  rw [sum_sliceRatio, card_cubeLargerSide_eq_card_cubeTriples]

/-- The cube class changes either count by at most the cube root. -/
private theorem tendsto_deletionCount_pair_cube_powers (kind : TupleKind) :
    Tendsto (fun N : ℕ => (deletionCount kind 2 3 (N ^ 3) (by decide) : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 cubePairLimit) := by
  have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hsum := tendsto_larger_cubeClasses_powers.add hzero
  rw [add_zero] at hsum
  refine tendsto_larger_cubeClasses_powers.squeeze' hsum ?_ ?_
  · exact Filter.Eventually.of_forall fun N => div_le_div_of_nonneg_right (by
      rw [deletionCount_pair_cube]
      exact_mod_cast Nat.le_add_right _ _) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have heq : (1 : ℝ) / N = N / (N : ℝ) ^ 2 := by field_simp
    rw [heq, ← add_div, ← Nat.cast_add, deletionCount_pair_cube, card_cubeClass_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast (show (cubeLargerSide (N ^ 3)).card + (match kind with
      | .distinct => N - 1
      | .repeated => N) ≤ (cubeLargerSide (N ^ 3)).card + N from by cases kind <;> simp)

/-- The cube-pair deletion counts have the same positive finite limit after normalisation. -/
theorem tendsto_deletionCount_pair_cube (kind : TupleKind) :
    Tendsto (fun n : ℕ => (deletionCount kind 2 3 n (by decide) : ℝ) / (n : ℝ) ^ (2 / (3 : ℝ)))
      atTop (𝓝 cubePairLimit) :=
  tendsto_normalised_of_powers (deletionCount_mono kind (by decide : 0 < 2)) (by decide : 3 ≠ 0)
    (tendsto_deletionCount_pair_cube_powers kind)

end

end Problem34
