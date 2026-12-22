module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Balancing primes in `(Q/8,Q]`

Subtract the Chebyshev bounds at the endpoints. Each prime contributes between
`log Q / 2` and `log Q` once `Q ≥ 64`.
-/

namespace Problem34

open Finset Filter Real
open scoped BigOperators Topology

noncomputable section

/-- The balancing primes in `(Q/8,Q]`. -/
def balancingPrimes (Q : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊Q⌋₊ \ Nat.primesLE ⌊Q / 8⌋₊

/-- The exact real endpoint and primality conditions for a balancing prime. -/
theorem mem_balancingPrimes {Q : ℝ} (hQ : 0 ≤ Q) {p : ℕ} :
    p ∈ balancingPrimes Q ↔ p.Prime ∧ Q / 8 < (p : ℝ) ∧ (p : ℝ) ≤ Q := by
  simp only [balancingPrimes, Finset.mem_sdiff, Nat.mem_primesLE,
    Nat.le_floor_iff hQ, Nat.le_floor_iff (by positivity : 0 ≤ Q / 8), ← not_le]
  exact ⟨fun ⟨⟨hi, hp⟩, lo⟩ => ⟨hp, fun h => lo ⟨h, hp⟩, hi⟩,
    fun ⟨hp, lo, hi⟩ => ⟨⟨hi, hp⟩, fun h => lo h.1⟩⟩

private theorem eventually_theta_lower :
    ∀ᶠ Q : ℝ in atTop, log 2 / 2 * Q ≤ Chebyshev.theta Q := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hroot : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hc : Tendsto (fun x : ℝ => (2 * log 2) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun x : ℝ => (2 * log 2) / x + log x / x + 2 * (log x / √x))
      atTop (𝓝 0) := by simpa using (hc.add hlog).add (hroot.const_mul 2)
  have hl₂ : 0 < log 2 / 2 := div_pos (log_pos (by norm_num)) (by norm_num)
  filter_upwards [(tendsto_order.mp hl).2 _ hl₂, eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  have hx₀ : 0 < x := by linarith
  have hroot' : (log x / √x) * x = √x * log x := by
    calc
      _ = (log x / √x) * (√x) ^ 2 := by rw [sq_sqrt hx₀.le]
      _ = _ := by have hs := sqrt_pos.mpr hx₀; field_simp
  have herr := mul_lt_mul_of_pos_right hx hx₀
  rw [add_mul, add_mul, div_mul_cancel₀ _ hx₀.ne', div_mul_cancel₀ _ hx₀.ne',
    mul_assoc, hroot'] at herr
  have hlogx : log (x + 2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) hx₀.ne']
    exact log_le_log (by positivity) (by linarith)
  linarith [Chebyshev.theta_ge' (by linarith : 1 ≤ x)]

/-- For sufficiently large `Q`, the balancing interval has order `Q/log Q` primes. -/
theorem eventually_card_balancingPrimes :
    ∀ᶠ Q : ℝ in atTop, log 2 / 4 * Q / log Q ≤ (balancingPrimes Q).card ∧
      ((balancingPrimes Q).card : ℝ) ≤ 2 * log 4 * Q / log Q := by
  filter_upwards [eventually_theta_lower, eventually_ge_atTop (64 : ℝ)] with Q hθ hQ
  have hp : 0 < Q := by linarith
  have hlog : 0 < log Q := log_pos (by linarith)
  have hsubset : Nat.primesLE ⌊Q / 8⌋₊ ⊆ Nat.primesLE ⌊Q⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hsum : ∑ p ∈ balancingPrimes Q, log p = Chebyshev.theta Q - Chebyshev.theta (Q / 8) := by
    rw [balancingPrimes, sum_sdiff_eq_sub hsubset, Chebyshev.theta_eq_sum_primesLE,
      Chebyshev.theta_eq_sum_primesLE]
  have hlog₄ : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hlog₆₄ : log (64 : ℝ) = 2 * log 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, log_pow]
    norm_num
  constructor
  · apply (div_le_iff₀ hlog).mpr
    calc
      _ ≤ ∑ p ∈ balancingPrimes Q, log p := by
        rw [hsum]
        have h := Chebyshev.theta_le_log4_mul_x (show 0 ≤ Q / 8 by positivity)
        rw [hlog₄] at h
        linarith
      _ ≤ ∑ p ∈ balancingPrimes Q, log Q := by
        refine sum_le_sum fun p hmem => ?_
        obtain ⟨hP, _, hpQ⟩ := (mem_balancingPrimes hp.le).mp hmem
        exact log_le_log (by exact_mod_cast hP.pos) hpQ
      _ = _ := by simp [nsmul_eq_mul]
  · apply (le_div_iff₀ hlog).mpr
    have hlo : log Q / 2 ≤ log (Q / 8) := by
      rw [log_div hp.ne' (by norm_num)]
      have h := log_le_log (by norm_num : (0 : ℝ) < 64) hQ
      rw [hlog₆₄] at h
      linarith
    have hsumlo : ((balancingPrimes Q).card : ℝ) * (log Q / 2) ≤
        ∑ p ∈ balancingPrimes Q, log p := by
      calc
        _ = ∑ p ∈ balancingPrimes Q, log Q / 2 := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          refine sum_le_sum fun p hmem => hlo.trans ?_
          obtain ⟨_, hpQ, _⟩ := (mem_balancingPrimes hp.le).mp hmem
          exact log_le_log (by positivity) hpQ.le
    have hsumhi : (∑ p ∈ balancingPrimes Q, log p) ≤ log 4 * Q := by
      rw [hsum]
      linarith [Chebyshev.theta_le_log4_mul_x hp.le, Chebyshev.theta_nonneg (Q / 8)]
    linarith

end

end Problem34
