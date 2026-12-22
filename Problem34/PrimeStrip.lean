module

public import Problem34.PrimeMass
public import Problem34.Samples
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Prime intervals of fixed log-log width

The reciprocal mass differs from the width by a single absolute constant.
Beyond a fixed initial cutoff each slot retains the required mass even
after all earlier choices have been discarded.
-/

namespace Problem34
open Finset Real
noncomputable section

/-- Upper integer endpoint of a prime interval in the log-log coordinate. -/
def primeCut (x : ℝ) := ⌊exp (exp x)⌋₊

/-- Primes with logarithms in (exp a, exp b]. -/
def primeStrip (a b : ℝ) := Nat.primesLE (primeCut b) \ Nat.primesLE (primeCut a)

/-- The exact interval convention including both boundary tests. -/
theorem mem_primeStrip {a b : ℝ} {p : ℕ} :
    p ∈ primeStrip a b ↔ Nat.Prime p ∧ exp a < log p ∧ log p ≤ exp b := by
  simp only [primeStrip, mem_sdiff, Nat.mem_primesLE, primeCut, Nat.le_floor_iff (exp_pos _).le]
  by_cases hp : Nat.Prime p
  · have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [Real.lt_log_iff_exp_lt hp', Real.log_le_iff_le_exp hp']
    simp [hp, and_comm]
  simp [hp]

/-- The double exponential loses at most one unit of log-log width on rounding. -/
private theorem cut_bounds {x : ℝ} (hx : 1 ≤ x) :
    2 ≤ primeCut x ∧ x - 1 ≤ log (log (primeCut x)) ∧ log (log (primeCut x)) ≤ x := by
  have h₁ : 1 ≤ exp (x - 1) := one_le_exp_iff.mpr (sub_nonneg.mpr hx)
  have h₂ : exp (x - 1) + 1 ≤ exp x := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (x - 1)).le
    rw [← exp_add, sub_add_cancel] at h
    linarith
  have h₃ : exp (exp (x - 1)) + 1 ≤ exp (exp x) := by
    apply le_trans _ (exp_le_exp.mpr h₂)
    rw [exp_add]
    nlinarith [add_one_le_exp (exp (x - 1)), add_one_le_exp 1]
  have hl : exp (exp (x - 1)) ≤ primeCut x := by
    unfold primeCut
    linarith [Nat.lt_floor_add_one (exp (exp x))]
  have hcut : (2 : ℝ) ≤ primeCut x := by linarith [add_one_le_exp (exp (x - 1))]
  have hpos : (1 : ℝ) < primeCut x := by linarith
  have hlo : exp (x - 1) ≤ log (primeCut x) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hl
  refine ⟨by exact_mod_cast hcut, (Real.le_log_iff_exp_le (log_pos hpos)).mpr hlo, ?_⟩
  rw [Real.log_le_iff_le_exp (log_pos hpos), Real.log_le_iff_le_exp (zero_lt_one.trans hpos)]
  exact Nat.floor_le (exp_pos _).le

/-- A uniform error bound for the reciprocal prime mass of every late interval. -/
theorem primeStrip_mass :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |(∑ p ∈ primeStrip a b, 1 / (p : ℝ)) - (b - a)| ≤ H := by
  obtain ⟨C, hc, hm⟩ := primeReciprocalMass_bound
  refine ⟨2 * C + 1, by linarith, fun a b ha hab => ?_⟩
  obtain ⟨ha₂, ha₁, ha₃⟩ := cut_bounds ha
  obtain ⟨hb₂, hb₁, hb₃⟩ := cut_bounds (ha.trans hab)
  have hs : Nat.primesLE (primeCut a) ⊆ Nat.primesLE (primeCut b) :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (exp_le_exp.mpr hab)))
  rw [primeStrip, sum_sdiff_eq_sub hs, abs_le]
  constructor <;> linarith [(abs_le.mp (hm _ ha₂)).1, (abs_le.mp (hm _ ha₂)).2,
    (abs_le.mp (hm _ hb₂)).1, (abs_le.mp (hm _ hb₂)).2]

end
end Problem34
