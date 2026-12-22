module

public import Problem34.GapConstants
public import Problem34.GeometricEntropy

@[expose] public section

/-! At a least positive gap of at least 400, the truncated geometric ratio
lies in the short rational interval used for the tail entropy estimates. -/

open Finset Real

namespace Problem34

/-- Finite summation of the index-weighted geometric terms. -/
theorem weighted_geom_mul (q : ℕ) (y : ℝ) :
    (∑ j ∈ range (q + 1), (j : ℝ) * y ^ j) * (1 - y) =
      y * geomSum q y - (q + 1 : ℝ) * y ^ (q + 1) := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    simp only [geomSum] at ih ⊢
    rw [sum_range_succ (n := q + 1), sum_range_succ (f := fun j => y ^ j) (n := q + 1),
      add_mul, ih, pow_succ y (q + 1)]
    push_cast
    ring

private theorem mean_below_infinite {k q : ℕ} (hk : 0 < k) {y : ℝ}
    (hy : 0 < y) (hm : meanValue k q y = 0) : (q : ℝ) / k * (1 - y) ≤ y := by
  have hs := geomSum_pos q hy
  have he := geometricMass_mean hk hy hm
  simp_rw [geometricMass, ← mul_div_assoc, ← sum_div] at he
  have he' := (div_eq_iff hs.ne').mp he
  have h := weighted_geom_mul q y
  rw [he'] at h
  apply le_of_mul_le_mul_right ?_ hs
  calc
    _ = ((q : ℝ) / k * geomSum q y) * (1 - y) := by ring
    _ = _ := h
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The least positive gap in the tail has a sharply bracketed geometric parameter. -/
theorem minimal_gap_tail_parameters {k q : ℕ} (hk : 3 ≤ k) (hq : 400 ≤ q)
    (hgt : 2 < threshold k q) (hmin : ∀ s, 0 < s → s < q → threshold k s ≤ 2)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hm : meanValue k q y = 0) :
    (100 : ℝ) / 341 < (q : ℝ) / k ∧ (q : ℝ) / k < 100 / 339 ∧
      (226 : ℝ) / 1000 < y ∧ y < 228 / 1000 := by
  obtain ⟨h₁, h₂⟩ := minimal_positive_gap_numeric_bounds hk hgt hmin
  obtain ⟨_, hqk, _⟩ := minimal_positive_gap_bounds hk (by omega) hgt hmin
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlo : (100 : ℝ) / 341 < (q : ℝ) / k := by
    apply (div_lt_div_iff₀ (by norm_num) hk').mpr
    simpa [mul_comm] using (show (100 : ℝ) * k < 341 * q by exact_mod_cast h₁)
  have hcomp : 339 * q < 100 * k := by have := h₂ (by omega); omega
  have hhi : (q : ℝ) / k < 100 / 339 := by
    apply (div_lt_div_iff₀ hk' (by norm_num)).mpr
    simpa [mul_comm] using (show (339 : ℝ) * q < 100 * k by exact_mod_cast hcomp)
  refine ⟨hlo, hhi, ?_, ?_⟩
  · by_contra! hh
    have hf := mean_below_infinite (by omega : 0 < k) hy.1 hm
    have hlow := mul_le_mul_of_nonneg_left (show 1 - (226 : ℝ) / 1000 ≤ 1 - y by linarith)
      (show 0 ≤ (q : ℝ) / k by positivity)
    linarith [hlow.trans (hf.trans hh)]
  · have htest : 0 < ∑ j ∈ range 8, ((k : ℝ) * j - q) * ((228 : ℝ) / 1000) ^ j := by
      norm_num [sum_range_succ]
      linarith [show (339 : ℝ) * q < 100 * k by exact_mod_cast hcomp]
    have htest' : 0 < meanValue k q ((228 : ℝ) / 1000) := by
      refine htest.trans_le (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_)
      intro j _ hj
      have hj' : (1 : ℝ) ≤ j := by
        exact_mod_cast (show 1 ≤ j by rw [mem_range] at hj; omega)
      have hmul := mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℝ) k)
      exact mul_nonneg (by linarith [show (q : ℝ) ≤ k by exact_mod_cast hqk.le]) (by positivity)
    by_contra! hh
    have hh' := meanValue_mono_of_gap_le hqk.le (by norm_num : (0 : ℝ) ≤ 228 / 1000) hh
    rw [hm] at hh'
    exact htest'.not_ge hh'

/-- The geometric masses in the tail have a uniform rational majorant. -/
theorem geometricMass_tail_le {q : ℕ} (hq : 400 ≤ q) {y : ℝ}
    (hlo : (226 : ℝ) / 1000 ≤ y) (hhi : y ≤ 228 / 1000) (j : ℕ) :
    geometricMass q y j ≤ (775 : ℝ) / 1000 * ((228 : ℝ) / 1000) ^ j := by
  let u : ℝ := 228 / 1000
  have hy : 0 < y := by linarith
  have hy₁ : y < 1 := by linarith
  have hsub : 0 < 1 - y := sub_pos.mpr hy₁
  have hp : y ^ (q + 1) ≤ u ^ 8 :=
    (pow_le_pow_left₀ hy.le hhi _).trans (pow_le_pow_of_le_one (by norm_num [u])
      (by norm_num [u]) (by omega))
  have hup : 0 < 1 - u ^ 8 := by norm_num [u]
  have hden : 0 < 1 - y ^ (q + 1) := by linarith
  have hratio : (1 - y) / (1 - y ^ (q + 1)) ≤ (775 : ℝ) / 1000 := by
    refine (div_le_div₀ (by norm_num : 0 ≤ (774 : ℝ) / 1000) (by linarith) hup
      (by linarith : 1 - u ^ 8 ≤ 1 - y ^ (q + 1))).trans ?_
    norm_num [u]
  have hgeom := geom_sum_mul_neg y (q + 1)
  change geomSum q y * (1 - y) = 1 - y ^ (q + 1) at hgeom
  calc
    _ = ((1 - y) / (1 - y ^ (q + 1))) * y ^ j := by
      unfold geometricMass
      rw [← hgeom]
      field_simp [(geomSum_pos q hy).ne', hsub.ne']
    _ ≤ _ := mul_le_mul hratio (pow_le_pow_left₀ hy.le hhi j) (pow_nonneg hy.le _) (by norm_num)

end Problem34
