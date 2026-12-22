module

public import Problem34.Base
public import Problem34.Diagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-!
# Transfer from perfect powers

Monotonicity bounds the counts by their values at the neighbouring `d`th powers.
The ratio of the two endpoint normalisers tends to one, so the bounds transfer
finite limits and divergence to positive infinity to arbitrary indices.
-/

namespace Problem34

open Filter
open scoped Topology

/-- At the endpoint `N^d` the normaliser is `N^k`. -/
private theorem rpow_of_nat_pow (k : ℕ) {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    ((N ^ d : ℕ) : ℝ) ^ ((k : ℝ) / d) = (N : ℝ) ^ k := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Real.rpow_natCast]

/-- Integer roots of fixed positive order grow without bound. -/
private theorem tendsto_nthRoot {d : ℕ} (hd : d ≠ 0) :
    Tendsto (Nat.nthRoot d) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N => ⟨N ^ d, fun _ => (Nat.le_nthRoot_iff hd).mpr⟩

/-- The ratio of the lower to the upper normaliser tends to one. -/
private theorem tendsto_div_succ_pow (k : ℕ) :
    Tendsto (fun N : ℕ => ((N : ℝ) / (N + 1)) ^ k) atTop (𝓝 1) := by
  simpa only [one_pow] using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow k

/-- Bound a normalised count by the two adjusted endpoint values. -/
private theorem eventually_bracket_normalised {f : ℕ → ℕ} (hf : Monotone f) {k d : ℕ}
    (hd : d ≠ 0) :
    ∀ᶠ n in atTop,
      let N := Nat.nthRoot d n
      let g := fun m : ℕ => (f (m ^ d) : ℝ) / (m : ℝ) ^ k
      let r := ((N : ℝ) / (N + 1)) ^ k
      let x := (f n : ℝ) / (n : ℝ) ^ ((k : ℝ) / d)
      g N * r ≤ x ∧ x ≤ g (N + 1) * r⁻¹ := by
  filter_upwards [(tendsto_nthRoot hd).eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  set N := Nat.nthRoot d n
  change 0 < N at hn
  have hlo : N ^ d ≤ n := Nat.pow_nthRoot_le (Or.inl hd)
  have hhi : n ≤ (N + 1) ^ d := (Nat.lt_pow_nthRoot_add_one hd n).le
  have hr : 0 ≤ (k : ℝ) / d := by positivity
  have hlo' : (N : ℝ) ^ k ≤ (n : ℝ) ^ ((k : ℝ) / d) := by
    rw [← rpow_of_nat_pow k hd N]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) hr
  have hhi' : (n : ℝ) ^ ((k : ℝ) / d) ≤ ((N : ℝ) + 1) ^ k := by
    rw [← Nat.cast_succ, ← rpow_of_nat_pow k hd (N + 1)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) hr
  dsimp only
  rw [Nat.cast_succ, div_pow, inv_div, div_mul_div_cancel₀ (by positivity : (N : ℝ) ^ k ≠ 0),
    div_mul_div_cancel₀ (by positivity : ((N : ℝ) + 1) ^ k ≠ 0)]
  exact ⟨div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hf hlo)
      (lt_of_lt_of_le (by positivity) hlo') hhi',
    div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hf hhi) (by positivity) hlo'⟩

/-- A finite normalised limit along `d`th powers transfers to all natural indices. -/
theorem tendsto_normalised_of_powers {f : ℕ → ℕ} (hf : Monotone f) {k d : ℕ} (hd : d ≠ 0)
    {L : ℝ} (h : Tendsto (fun N : ℕ => (f (N ^ d) : ℝ) / (N : ℝ) ^ k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ ((k : ℝ) / d)) atTop (𝓝 L) := by
  have hN := tendsto_nthRoot hd
  have hN' : Tendsto (fun n => Nat.nthRoot d n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) hN
  have hratio := (tendsto_div_succ_pow k).comp hN
  have hleft := (h.comp hN).mul hratio
  have hright := (h.comp hN').mul (hratio.inv₀ one_ne_zero)
  simp only [inv_one, mul_one] at hleft hright
  obtain ⟨hlo, hhi⟩ := eventually_and.mp (eventually_bracket_normalised (k := k) hf hd)
  exact hleft.squeeze' hright hlo hhi

/-- A normalised limit of positive infinity along `d`th powers transfers to all indices. -/
theorem tendsto_normalised_atTop_of_powers {f : ℕ → ℕ} (hf : Monotone f) {k d : ℕ}
    (hd : d ≠ 0) (h : Tendsto (fun N : ℕ => (f (N ^ d) : ℝ) / (N : ℝ) ^ k) atTop atTop) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ ((k : ℝ) / d)) atTop atTop := by
  have hN := tendsto_nthRoot hd
  have hratio := (tendsto_div_succ_pow k).comp hN
  have hlo := (h.comp hN).atTop_mul_pos zero_lt_one hratio
  exact tendsto_atTop_mono' _ (eventually_and.mp (eventually_bracket_normalised hf hd)).1 hlo

/-- For `k ≥ 3`, both diagonal counts are negligible compared with `n^(k/(k+1))`. -/
theorem tendsto_diagonal_deletionCount (kind : TupleKind) {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ =>
      (deletionCount kind k (k + 1) n (by omega) : ℝ) / (n : ℝ) ^ ((k : ℝ) / (k + 1 : ℕ)))
      atTop (𝓝 0) := by
  have hkpos : 0 < k := by omega
  apply tendsto_normalised_of_powers (deletionCount_mono kind hkpos) (Nat.succ_ne_zero k)
  refine tendsto_order.mpr
    ⟨fun a ha => Eventually.of_forall fun N => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  have hd : 4 ≤ k + 1 := Nat.succ_le_succ hk
  obtain ⟨N₀, hN₀⟩ := PowerDiagonal.diagonal_sparse_deletions hd (half_pos hε)
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N hN hNpos
  obtain ⟨D, hD, hc, havoid⟩ := hN₀ N hN
  simp only [Nat.add_sub_cancel] at hc havoid
  have hcount := deletionCount_le_of_no_product kind hkpos hD havoid
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr hcount).trans hc

end Problem34
