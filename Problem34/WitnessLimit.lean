module

public import Problem34.DeletionMass
public import Problem34.BlockGain
public import Problem34.DiagonalTransfer

@[expose] public section

/-!
# Divergence from the two entropy inequalities

At `N^d` use the maximum number of complete blocks. The gain
over the average overlap tends to infinity even after accounting for the
balancing primes. Monotonicity then fills every gap between dth powers.
-/

namespace Problem34
open Real Filter

variable {k q : ℕ}

/-- Combine gain and mass at the same scale to bound the normalised count. -/
private theorem ratio_of_gain {T C L Y x P D : ℝ}
    (hy : 0 < Y) (hc : 0 < C) (hp : 0 < P) (hx : 0 < x)
    (hg : T * C * Y * x ≤ L) (hb : P / x * L ≤ C * D * Y) :
    T ≤ D / P := by
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (mul_pos hc hy)
  calc
    _ = P / x * (T * C * Y * x) := by field_simp
    _ ≤ P / x * L := mul_le_mul_of_nonneg_left hg (div_pos hp hx).le
    _ ≤ C * D * Y := hb
    _ = _ := by ring

/-- Choose the block count and apply the strict gain along the perfect powers. -/
private theorem powers_limit_of_witness (hk : 0 < k) (hq : 0 < q)
    {P : WitnessPattern k q → ℝ} (hP : IsEntropyWitness P) :
    Tendsto (fun N : ℕ =>
      (deletionCount .distinct k (k + q) (N ^ (k + q)) hk : ℝ) / (N : ℝ) ^ k) atTop atTop := by
  obtain ⟨H, hH, hstrip⟩ := primeStrip_mass
  have hH' : 0 ≤ H + 1 := by linarith
  obtain ⟨b⟩ := primeBlock_of_witness hk hP hH'
  obtain ⟨C, hc, hb⟩ := eventually_deletion_mass hk hq hH' b
  let s := Fintype.card (PatternSlot b.copies)
  let R := b.mass + (H + 1)
  let A := blockBudget s R
  have hr : 0 < R := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr b.mass_pos) hH'
  have ha : 0 < A := by unfold A blockBudget; positivity
  apply tendsto_atTop.2
  intro T
  have hg := eventually_block_gain (A := A * exp R) b.score_pos b.gain
    (show 0 ≤ (s : ℝ) * s by positivity) (mul_nonneg (le_max_right T 0) hc.le)
  filter_upwards [hb, blockLength_bounds hr ha, (blockLength_tendsto hr A).eventually hg,
    eventually_ge_atTop 2] with N hd hN hg' hn
  let m := blockLength R A N
  have hn' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := log_pos hn'
  obtain ⟨U, hU⟩ := exists_sampleSupply (PatternSlot b.copies) hH hstrip
    (show 1 ≤ (b.mass : ℝ) by exact_mod_cast b.mass_pos) (by omega : 0 < N)
    (show R = b.mass + (H + 1) from rfl) hN.1
  have hsc := b.score_pos
  have hy : 0 < (m * ((s : ℝ) * s) + 1) ^ k * b.score ^ m := by positivity
  exact (le_max_left T 0).trans (ratio_of_gain hy hc (pow_pos (zero_lt_one.trans hn') _)
    (pow_pos hlog _) (hg' (log N) hlog.le hN.2) (hd hU))

/-- A symmetric witness proves divergence on all integers, for both tuple rules. -/
theorem tendsto_deletionCount_of_witness (kind : TupleKind) (hk : 0 < k) (hq : 0 < q)
    {P : WitnessPattern k q → ℝ} (hP : IsEntropyWitness P) :
    Tendsto (fun n : ℕ => (deletionCount kind k (k + q) n hk : ℝ) /
      (n : ℝ) ^ ((k : ℝ) / (k + q : ℕ))) atTop atTop := by
  apply tendsto_normalised_atTop_of_powers (deletionCount_mono kind hk) (by omega)
  apply tendsto_atTop_mono _ (powers_limit_of_witness hk hq hP)
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  cases kind with
  | distinct => exact le_rfl
  | repeated => exact Nat.cast_le.mpr (deletionCount_distinct_le_repeated hk)

end Problem34
