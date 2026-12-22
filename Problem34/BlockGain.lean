module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The strict block gain beats the polynomial overlap loss

The bound is uniform over all positive scales up to a fixed multiple
of the exponential size of the final block.
-/

namespace Problem34
open Real Filter
open scoped Topology

/-- Exponential growth absorbs the polynomial loss and the k logarithms. -/
theorem eventually_block_gain {k : ℕ} {R D L : ℝ} (hd : 0 < D)
    (hg : exp (k * R) * D < L) {s A B : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ B) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ A * exp (m * R) →
      B * ((m * s + 1) ^ k * D ^ m) * x ^ k ≤ L ^ m := by
  let G := exp (k * R) * D
  have hG : 0 < G := mul_pos (exp_pos _) hd
  have hratio : 1 < L / G := (one_lt_div hG).mpr hg
  let C := B * (s + 1) ^ k * A ^ k
  have ht : Tendsto (fun m : ℕ => C * ((m : ℝ) ^ k / (L / G) ^ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt k hratio).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
    with m h hm
  intro x hx hx'
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hpoly : m * s + 1 ≤ (m : ℝ) * (s + 1) := by linarith
  have he : exp (m * R) ^ k = exp (k * R) ^ m := by
    rw [← exp_nat_mul, ← exp_nat_mul, mul_left_comm]
  change C * ((m : ℝ) ^ k / (L / G) ^ m) < 1 at h
  rw [← mul_div_assoc, div_pow, div_div_eq_mul_div, div_lt_iff₀
    (pow_pos (hG.trans hg) m), one_mul] at h
  calc
    _ ≤ B * (((m : ℝ) * (s + 1)) ^ k * D ^ m) * (A * exp (m * R)) ^ k := by gcongr
    _ = C * (m : ℝ) ^ k * G ^ m := by
      unfold C G
      rw [mul_pow, mul_pow, mul_pow, he]
      ring
    _ ≤ _ := h.le

end Problem34
