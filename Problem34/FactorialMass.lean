module

public import Problem34.EntropyWitness
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Passing from entropy inequalities to fixed integer multiplicities

The elementary bound log(n!) ≤ (n+1) log(n+1) − n suffices. The shift by one
avoids any separate estimate for vanishing pattern masses.
-/

open Real Filter Finset
open scoped Topology
namespace Problem34

/-- An upper bound on log factorial, including the empty product. -/
theorem log_factorial_shift (n : ℕ) :
    log (n.factorial : ℝ) ≤ (n + 1 : ℝ) * log (n + 1) - n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne' : (n.factorial : ℝ) ≠ 0)]
    have h := log_le_sub_one_of_pos
      (show 0 < ((n : ℝ) + 1) / (n + 1 + 1) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) + 1 + 1 by positivity)
    rw [sub_mul _ 1, div_mul_cancel₀ _ (by positivity)] at h'
    linarith

private noncomputable def massLower (N n : ℕ) : ℝ :=
  negMulLog (((n : ℝ) + 1) / N) + (n : ℝ) / N - negMulLog (1 / (N : ℝ))

/-- The shifted factorial inequality bounds one colour class, including an empty one. -/
private theorem massLower_le {N : ℕ} (hN : 0 < N) (n : ℕ) :
    massLower N n * N ≤ (n : ℝ) * log N - log (n.factorial : ℝ) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  unfold massLower
  rw [negMulLog_eq_neg]
  dsimp only
  rw [log_div (by positivity) h.ne', log_div one_ne_zero h.ne', log_one]
  field_simp
  linarith [log_factorial_shift n]

/-- Continuity of negative x log x handles zero limiting mass. -/
private theorem tendsto_massLower {n : ℕ → ℕ} {x : ℝ}
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 x)) :
    Tendsto (fun N => massLower N (n N)) atTop (𝓝 (negMulLog x + x)) := by
  have ho : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h₁ := continuous_negMulLog.continuousAt.tendsto.comp (hn.add ho)
  have h₂ := continuous_negMulLog.continuousAt.tendsto.comp ho
  simpa only [Function.comp_def, massLower, add_div, add_zero, negMulLog_zero, sub_zero] using
    (h₁.add hn).sub h₂

/-- A strict entropy gap eventually beats the factorial cost of the rounded slots. -/
theorem eventually_factorial_gap {α : Type*} [Fintype α] {P : α → ℝ}
    (hP : ∑ i, P i = 1) {a : ℝ} (hgap : a / 2 - 1 + log 2 < finiteEntropy P)
    (H : ℝ) (m : ℕ → α → ℕ)
    (hm : ∀ i, Tendsto (fun N : ℕ => (m N i : ℝ) / N) atTop (𝓝 (2 * P i))) :
    ∀ᶠ N : ℕ in atTop,
      exp (a * (N + H)) * (↑(∏ i, (m N i).factorial) : ℝ) < (N : ℝ) ^ (∑ i, m N i) := by
  have hlim : Tendsto (fun N => ∑ i, massLower N (m N i)) atTop
      (𝓝 (∑ i, (negMulLog (2 * P i) + 2 * P i))) :=
    tendsto_finsetSum univ fun i _ => tendsto_massLower (n := fun N => m N i) (hm i)
  have hs : a < ∑ i, (negMulLog (2 * P i) + 2 * P i) := by
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hP]
    have hn : negMulLog 2 = -(2 * log 2) := by rw [negMulLog_eq_neg]
    rw [hn]
    unfold finiteEntropy at hgap
    linarith
  have ha : Tendsto (fun N : ℕ => a + a * H / (N : ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (a * H)).const_add a
  filter_upwards [ha.eventually_lt hlim hs, eventually_gt_atTop 0] with N hlt hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hf (i : α) : 0 < ((m N i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Nat.cast_prod]
  apply (log_lt_log_iff (mul_pos (exp_pos _) (prod_pos fun i _ => hf i)) (pow_pos hpos _)).mp
  rw [Real.log_mul (exp_pos _).ne' (prod_pos (fun i _ => hf i)).ne', log_exp,
    Real.log_prod (fun i _ => (hf i).ne'), log_pow, Nat.cast_sum]
  have hh := mul_lt_mul_of_pos_right hlt hpos
  rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at hh
  have hsum := sum_le_sum (s := univ) fun i _ => massLower_le hN (m N i)
  simp only [sum_sub_distrib, ← sum_mul] at hsum
  linarith

end Problem34
