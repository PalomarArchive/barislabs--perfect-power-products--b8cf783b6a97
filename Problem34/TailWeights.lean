module

public import Problem34.WitnessAssembly
public import Problem34.TailParameters
public import Problem34.TailCertificate
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-! Rational upper bounds on the high orbit weights in the tail. The
multiplicity floor costs at most one in the retained labels, and at most a
factor of two for all remaining labels. -/

open Finset Real

namespace Problem34

/-- The retained orbit multiplicity per coordinate has the stated lower bound. -/
theorem tail_multiplicity_lower {k q j : ℕ} (hk : 0 < k) (hq : 400 ≤ q) (hj : j ∈ Icc 2 8)
    (hr : (tailRatio : ℝ) ≤ (q : ℝ) / k) :
    (tailU j : ℝ) ≤ (↑(q / j) : ℝ) / k := by
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := (mem_Icc.mp hj).1; omega)
  have hj₁ : (j : ℝ) ≤ 400 := by exact_mod_cast ((mem_Icc.mp hj).2.trans (by decide : 8 ≤ 400))
  have hf := Nat.lt_floor_add_one ((q : ℝ) / j)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hf
  have hq' : (400 : ℝ) ≤ q := by exact_mod_cast hq
  have he : (1 / (j : ℝ) - 1 / 400) * q ≤ (↑(q / j) : ℝ) := by
    rw [show (1 / (j : ℝ) - 1 / 400) * q = (q : ℝ) / j - q / 400 by ring]
    linarith
  calc
    _ = (tailRatio : ℝ) * (1 / (j : ℝ) - 1 / 400) := by unfold tailU; push_cast; rfl
    _ ≤ ((q : ℝ) / k) * (1 / (j : ℝ) - 1 / 400) :=
      mul_le_mul_of_nonneg_right hr
        (sub_nonneg.mpr (one_div_le_one_div_of_le hj₀ hj₁))
    _ = ((1 / (j : ℝ) - 1 / 400) * q) / k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)

/-- The specific upper weights for labels two through eight. -/
theorem tail_orbitWeight_le {k q j : ℕ} (hk : 0 < k) (hq : 400 ≤ q) (hj : j ∈ Icc 2 8)
    (hr : (tailRatio : ℝ) ≤ (q : ℝ) / k) {y : ℝ}
    (hlo : (226 : ℝ) / 1000 ≤ y) (hhi : y ≤ 228 / 1000) :
    geometricOrbitWeights k q y j ≤ (tailB j : ℝ) := by
  have hju : j ≤ q := (mem_Icc.mp hj).2.trans (by omega)
  have hj₀ : 0 < j := by have := (mem_Icc.mp hj).1; omega
  have hj₁ : j ≠ 1 := by have := (mem_Icc.mp hj).1; omega
  have hdiv : (↑(q / j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.div_pos hju hj₀).ne'
  rw [geometricOrbitWeights, if_neg hj₁]
  have he : (k : ℝ) * geometricMass q y j / (↑(q / j) : ℝ) =
      geometricMass q y j / ((↑(q / j) : ℝ) / k) := by field_simp
  rw [he]
  unfold tailB tailY
  push_cast
  exact div_le_div₀ (by positivity) (geometricMass_tail_le hq hlo hhi j)
    (tail_parameters_real hj).1 (tail_multiplicity_lower hk hq hj hr)

private theorem tail_geometric_sum {q : ℕ} (hq : 8 ≤ q) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    (∑ j ∈ Icc 9 q, (j : ℝ) * u ^ j) ≤ u ^ 9 * (9 - 8 * u) / (1 - u) ^ (2 : ℕ) := by
  have heq : Icc 9 q = Ioc 8 q := by ext j; simp only [mem_Icc, mem_Ioc]; omega
  rw [heq]
  clear heq
  have hden := (sub_pos.mpr hu₁).ne'
  have he : (∑ j ∈ Ioc 8 q, (j : ℝ) * u ^ j) =
      (u ^ 9 * (9 - 8 * u) - u ^ (q + 1) * ((q + 1 : ℝ) - q * u)) / (1 - u) ^ (2 : ℕ) := by
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih =>
      rw [sum_Ioc_succ_top hq, ih, Nat.cast_succ, show q.succ + 1 = (q + 1) + 1 by omega,
        pow_succ u (q + 1)]
      field_simp
      ring
  rw [he]
  have hmul := mul_le_mul_of_nonneg_left hu₁.le (Nat.cast_nonneg (α := ℝ) q)
  refine div_le_div_of_nonneg_right (sub_le_self _ ?_) (sq_nonneg _)
  exact mul_nonneg (pow_nonneg hu₀ _) (by linarith)

private theorem multiplicity_half {q j : ℕ} (hj : 0 < j) (hjq : j ≤ q) :
    (q : ℝ) / (2 * j) ≤ (↑(q / j) : ℝ) := by
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast hj
  have hdiv : (1 : ℝ) ≤ (↑(q / j) : ℝ) := by exact_mod_cast Nat.div_pos hjq hj
  have hf := Nat.lt_floor_add_one ((q : ℝ) / j)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hf
  rw [mul_comm (2 : ℝ), ← div_div]
  exact (div_le_iff₀ (by norm_num)).mpr (by linarith)

/-- The aggregate weight of every orbit from label nine onward is at most `tailRest`. -/
theorem tail_orbitWeights_sum_le {k q : ℕ} (hq : 400 ≤ q) (hkr : (k : ℝ) / q ≤ 341 / 100)
    {y : ℝ} (hlo : (226 : ℝ) / 1000 ≤ y) (hhi : y ≤ 228 / 1000) :
    (∑ j ∈ Icc 9 q, geometricOrbitWeights k q y j) ≤ (tailRest : ℝ) := by
  let u : ℝ := 228 / 1000
  let b : ℝ := 2 * (341 / 100) * (775 / 1000)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hweight (j : ℕ) (hj : j ∈ Icc 9 q) :
      geometricOrbitWeights k q y j ≤ b * ((j : ℝ) * u ^ j) := by
    have hj₀ : 0 < j := by have := (mem_Icc.mp hj).1; omega
    have hj₁ : j ≠ 1 := by have := (mem_Icc.mp hj).1; omega
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj₀
    rw [geometricOrbitWeights, if_neg hj₁]
    calc
      _ ≤ ((k : ℝ) * ((775 / 1000) * u ^ j)) / ((q : ℝ) / (2 * j)) :=
        div_le_div₀ (by dsimp [u]; positivity)
          (mul_le_mul_of_nonneg_left (geometricMass_tail_le hq hlo hhi j) (by positivity))
          (by positivity) (multiplicity_half hj₀ (mem_Icc.mp hj).2)
      _ = ((k : ℝ) / q) * (2 * (775 / 1000) * ((j : ℝ) * u ^ j)) := by field_simp
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hkr (by dsimp [u]; positivity)).trans_eq ?_
        dsimp [b]
        ring
  calc
    _ ≤ ∑ j ∈ Icc 9 q, b * ((j : ℝ) * u ^ j) := sum_le_sum hweight
    _ ≤ b * (u ^ 9 * (9 - 8 * u) / (1 - u) ^ (2 : ℕ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_geometric_sum (by omega) (by norm_num [u])
        (by norm_num [u])) (by norm_num [b])
    _ = _ := by unfold tailRest tailY; push_cast; dsimp [b, u]; ring

end Problem34
