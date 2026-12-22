module

public import Problem34.Threshold
public import Problem34.UpperLimit
public import Problem34.LargePowerPairs
public import Problem34.CubeLimits
public import Problem34.WitnessLimit
public import Problem34.WitnessExists

@[expose] public section

/-!
# The classification of Problem 34

For fixed k and d with `1 < k < d`, the threshold determines the limit for
both deletion ratios. The joint bounds hold exactly for two factors and cubes.
-/

namespace Problem34

open Filter
open scoped Topology

/-- The deletion count divided by the proposed scale `n^(k/d)`. -/
noncomputable def deletionRatio (kind : TupleKind) (k d : ℕ) (hk : 0 < k) (n : ℕ) : ℝ :=
  (deletionCount kind k d n hk : ℝ) / (n : ℝ) ^ ((k : ℝ) / d)

/-- Equality at the threshold occurs precisely for pairs and cubes. -/
theorem threshold_gap_eq_two_iff {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    threshold k (d - k) = 2 ↔ k = 2 ∧ d = 3 := by
  rw [threshold_eq_two_iff (by omega) (by omega)]
  omega

/-- The normalised deletion ratio tends to zero below the threshold. -/
theorem tendsto_deletionRatio_zero (kind : TupleKind) {k d : ℕ} (hk : 1 < k) (hd : k < d)
    (h : threshold k (d - k) < 2) :
    Tendsto (deletionRatio kind k d (by omega)) atTop (𝓝 0) := by
  have heq : k + (d - k) = d := by omega
  unfold deletionRatio
  simpa only [heq] using
    tendsto_deletionCount_zero_of_threshold_lt kind (k := k) (q := d - k) (by omega) (by omega) h

/-- Both cube-pair ratios converge to the same strictly positive constant. -/
theorem tendsto_deletionRatio_pair_cube (kind : TupleKind) :
    Tendsto (deletionRatio kind 2 3 (by decide)) atTop (𝓝 cubePairLimit) :=
  tendsto_deletionCount_pair_cube kind

/-- The normalised deletion ratio diverges above the threshold. -/
theorem tendsto_deletionRatio_atTop (kind : TupleKind) {k d : ℕ} (hk : 1 < k) (hd : k < d)
    (h : 2 < threshold k (d - k)) :
    Tendsto (deletionRatio kind k d (by omega)) atTop atTop := by
  by_cases hk₂ : k = 2
  · have hd₃ : d ≠ 3 := fun he => h.ne' ((threshold_gap_eq_two_iff hk hd).mpr ⟨hk₂, he⟩)
    subst k
    exact tendsto_deletionCount_pair_large kind (by omega)
  · have heq : k + (d - k) = d := by omega
    unfold deletionRatio
    obtain ⟨P, hP⟩ := exists_symmetric_entropy_witness (by omega) (by omega) h
    simpa only [heq] using
      tendsto_deletionCount_of_witness kind (by omega) (by omega) hP

/-- The trichotomy for every fixed `1 < k < d` and both deletion problems. -/
theorem problem34_limit_classification (kind : TupleKind) {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    (threshold k (d - k) < 2 →
      Tendsto (deletionRatio kind k d (Nat.lt_trans Nat.zero_lt_one hk)) atTop (𝓝 0)) ∧
    (2 < threshold k (d - k) →
      Tendsto (deletionRatio kind k d (Nat.lt_trans Nat.zero_lt_one hk)) atTop atTop) ∧
    (threshold k (d - k) = 2 ↔ k = 2 ∧ d = 3) ∧
    (threshold k (d - k) = 2 → 0 < cubePairLimit ∧
      Tendsto (deletionRatio kind k d (Nat.lt_trans Nat.zero_lt_one hk))
        atTop (𝓝 cubePairLimit)) := by
  refine ⟨tendsto_deletionRatio_zero kind hk hd, tendsto_deletionRatio_atTop kind hk hd,
    threshold_gap_eq_two_iff hk hd, fun ht => ⟨cubePairLimit_pos, ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := (threshold_gap_eq_two_iff hk hd).mp ht
  exact tendsto_deletionRatio_pair_cube kind

/-- Eventually the scale is positive, so division preserves both bounds. -/
private theorem eventual_power_bounds_iff {kind : TupleKind} {k d : ℕ} (hk : 0 < k) (c C : ℝ) :
    (∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) / d) ≤ deletionCount kind k d n hk ∧
        (deletionCount kind k d n hk : ℝ) ≤ C * (n : ℝ) ^ ((k : ℝ) / d)) ↔
      ∀ᶠ n : ℕ in atTop, c ≤ deletionRatio kind k d hk n ∧ deletionRatio kind k d hk n ≤ C := by
  apply eventually_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) ((k : ℝ) / d)
  rw [deletionRatio, le_div_iff₀ hp, div_le_iff₀ hp]

/-- For either version, `Θ(n^(k/d))` holds exactly for pairs and cubes. -/
theorem problem34_theta_iff (kind : TupleKind) {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) / d) ≤ deletionCount kind k d n (Nat.lt_trans Nat.zero_lt_one hk) ∧
        (deletionCount kind k d n (Nat.lt_trans Nat.zero_lt_one hk) : ℝ) ≤
          C * (n : ℝ) ^ ((k : ℝ) / d)) ↔
      k = 2 ∧ d = 3 := by
  constructor
  · rintro ⟨c, C, hc, hC, h⟩
    have hn := (eventual_power_bounds_iff (by omega) c C).mp h
    rcases lt_trichotomy (threshold k (d - k)) 2 with hlt | heq | hgt
    · have hlo := (tendsto_order.mp (tendsto_deletionRatio_zero kind hk hd hlt)).2 c hc
      obtain ⟨n, hle, hlt'⟩ := (hn.and hlo).exists
      exact (not_lt_of_ge hle.1 hlt').elim
    · exact (threshold_gap_eq_two_iff hk hd).mp heq
    · have hhi := (tendsto_deletionRatio_atTop kind hk hd hgt).eventually_gt_atTop C
      obtain ⟨n, hle, hgt'⟩ := (hn.and hhi).exists
      exact (not_lt_of_ge hle.2 hgt').elim
  · rintro ⟨rfl, rfl⟩
    have hc : 0 < cubePairLimit / 2 := half_pos cubePairLimit_pos
    have hC : 0 < 2 * cubePairLimit := mul_pos (by norm_num) cubePairLimit_pos
    refine ⟨cubePairLimit / 2, 2 * cubePairLimit, hc, hC,
      (eventual_power_bounds_iff (by decide) _ _).mpr ?_⟩
    have h := tendsto_order.mp (tendsto_deletionRatio_pair_cube kind)
    filter_upwards [h.1 _ (half_lt_self cubePairLimit_pos),
      h.2 _ (lt_two_mul_self cubePairLimit_pos)] with n h₁ h₂
    exact ⟨h₁.le, h₂.le⟩

/-- The joint chain of inequalities in the published question holds exactly for pairs and cubes. -/
theorem problem34_published_iff {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) / d) ≤
        deletionCount .distinct k d n (Nat.lt_trans Nat.zero_lt_one hk) ∧
        deletionCount .distinct k d n (Nat.lt_trans Nat.zero_lt_one hk) ≤
          deletionCount .repeated k d n (Nat.lt_trans Nat.zero_lt_one hk) ∧
        (deletionCount .repeated k d n (Nat.lt_trans Nat.zero_lt_one hk) : ℝ) ≤
          C * (n : ℝ) ^ ((k : ℝ) / d)) ↔
      k = 2 ∧ d = 3 := by
  constructor
  · rintro ⟨c, C, hc, hC, h⟩
    apply (problem34_theta_iff .distinct hk hd).mp
    refine ⟨c, C, hc, hC, h.mono ?_⟩
    intro n hn
    exact ⟨hn.1, ((Nat.cast_le (α := ℝ)).mpr hn.2.1).trans hn.2.2⟩
  · intro h
    obtain ⟨c, _, hc, _, h₁⟩ := (problem34_theta_iff .distinct hk hd).mpr h
    obtain ⟨_, C, _, hC, h₂⟩ := (problem34_theta_iff .repeated hk hd).mpr h
    refine ⟨c, C, hc, hC, ?_⟩
    filter_upwards [h₁, h₂] with n h₁' h₂'
    exact ⟨h₁'.1, deletionCount_distinct_le_repeated (by omega), h₂'.2⟩

end Problem34
