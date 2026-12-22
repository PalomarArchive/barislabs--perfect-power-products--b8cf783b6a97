module

public import Problem34.MangoldtMass

@[expose] public section

/-! Remove proper prime powers from the von Mangoldt estimate by discrete Abel
summation. The bound `ψ(x) - θ(x) ≤ C√x` controls their reciprocal mass. -/

open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction Chebyshev

namespace Problem34

/-- The partial sum of `a` up to and including `n`. -/
def primeMassPrefix (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), a i

/-- Discrete summation by parts with an inclusive upper endpoint. -/
theorem primeMassPrefix_mul (f a : ℕ → ℝ) (n : ℕ) :
    primeMassPrefix (fun i => f i * a i) n = f n * primeMassPrefix a n +
      ∑ i ∈ range n, (f i - f (i + 1)) * primeMassPrefix a i := by
  unfold primeMassPrefix
  have h := Finset.sum_range_by_parts f a (n + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  rw [h, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [← neg_mul, neg_sub]

/-- Drop the first two zero terms from a sum. -/
theorem primeMass_sum_range_eq_Ico_two {f : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∑ i ∈ range n, f i = ∑ i ∈ Ico 2 n, f i := by
  rw [range_eq_Ico, ← sum_Ico_consecutive f (by decide : 0 ≤ 2) hn, ← range_eq_Ico]
  norm_num [sum_range_succ, h0, h1]

/-- Sum successive differences on a finite interval. -/
theorem primeMass_sum_differences (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Ico m n, (f i - f (i + 1)) = f m - f n := by
  simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -f i) hmn

/-- The log-weighted prime reciprocal summand, extended by zero. -/
noncomputable def primeLogWeight (i : ℕ) : ℝ := if i.Prime then log (i : ℝ) / i else 0

private noncomputable def powerWeight (i : ℕ) : ℝ := if i.Prime then 0 else Λ i

/-- Proper prime powers contribute exactly the difference of Chebyshev's two functions. -/
private theorem prefix_powerWeight (n : ℕ) :
    primeMassPrefix powerWeight n = ψ n - θ n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter,
    primeMassPrefix, Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le n), sum_cons]
  rw [show powerWeight 0 = 0 by simp [powerWeight], zero_add]
  exact sum_congr rfl fun i _ => by by_cases hi : i.Prime <;> simp [powerWeight, hi]

/-- A telescoping bound for the differences in the first Abel summation. -/
private theorem sqrt_difference_bound {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    √x * (x⁻¹ - y⁻¹) ≤ 2 * ((√x)⁻¹ - (√y)⁻¹) := by
  have ha : 0 < √x := sqrt_pos.2 (by linarith)
  have hb : 0 < √y := sqrt_pos.2 (by linarith)
  have hab : √x ≤ √y := sqrt_le_sqrt hxy
  have hform : √x * (x⁻¹ - y⁻¹) = ((√x)⁻¹ - (√y)⁻¹) * (1 + √x / √y) := by
    calc
      _ = √x * ((√x ^ 2)⁻¹ - (√y ^ 2)⁻¹) := by rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]
      _ = _ := by field_simp [ha.ne', hb.ne']; ring
  rw [hform, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (inv_anti₀ ha hab))
  linarith [(div_le_one hb).mpr hab]

/-- Proper prime powers contribute uniformly bounded reciprocal mass. -/
private theorem powerMass_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      primeMassPrefix (fun i => (i : ℝ)⁻¹ * powerWeight i) n ≤ C := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  have hprefix (i : ℕ) : primeMassPrefix powerWeight i ≤ C * √(i : ℝ) := by
    rw [prefix_powerWeight]
    exact (hK i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  refine ⟨3 * C, by positivity, fun n hn => ?_⟩
  rw [primeMassPrefix_mul, primeMass_sum_range_eq_Ico_two hn]
  · have hfirst : (n : ℝ)⁻¹ * primeMassPrefix powerWeight n ≤ C := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      rw [inv_mul_le_iff₀ (by positivity), mul_comm (n : ℝ)]
      exact (hprefix n).trans (mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (.inr hn')) hC)
    have hsecond : (∑ i ∈ Ico 2 n,
        ((i : ℝ)⁻¹ - ((i + 1 : ℕ) : ℝ)⁻¹) * primeMassPrefix powerWeight i) ≤ 2 * C := by
      calc
        _ ≤ ∑ i ∈ Ico 2 n, (2 * C) * ((√(i : ℝ))⁻¹ - (√((i + 1 : ℕ) : ℝ))⁻¹) := by
          refine sum_le_sum fun i hi => ?_
          have hi_nat : 1 ≤ i := (by decide : 1 ≤ 2).trans (mem_Ico.mp hi).1
          have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi_nat
          have hi'' : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast i.le_succ
          have hδ := sub_nonneg.mpr (inv_anti₀ (by linarith : 0 < (i : ℝ)) hi'')
          calc
            _ ≤ _ * (C * √(i : ℝ)) := mul_le_mul_of_nonneg_left (hprefix i) hδ
            _ = C * (√(i : ℝ) * ((i : ℝ)⁻¹ - ((i + 1 : ℕ) : ℝ)⁻¹)) := by ring
            _ ≤ C * (2 * ((√(i : ℝ))⁻¹ - (√((i + 1 : ℕ) : ℝ))⁻¹)) :=
              mul_le_mul_of_nonneg_left (sqrt_difference_bound hi' hi'') hC
            _ = _ := by ring
        _ = 2 * C * ((√(2 : ℝ))⁻¹ - (√(n : ℝ))⁻¹) := by
          rw [← mul_sum, primeMass_sum_differences (fun i => (√(i : ℝ))⁻¹) hn]
          norm_num
        _ ≤ 2 * C := by
          have h2 : (√(2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_sqrt_of_sq_le (by norm_num))
          exact mul_le_of_le_one_right (by positivity) ((sub_le_self _ (by positivity)).trans h2)
    linarith
  · simp [primeMassPrefix, powerWeight]
  · simp [primeMassPrefix, powerWeight, sum_range_succ, Nat.not_prime_one]

/-- The prime log-weighted reciprocal mass differs from `log n` by a uniform constant. -/
theorem primeLogMass_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |primeMassPrefix primeLogWeight n - log (n : ℝ)| ≤ C := by
  obtain ⟨K, hK, hbound⟩ := powerMass_bound
  let C := log 4 + 5
  have hC : 0 ≤ C := by positivity
  refine ⟨C + K, by positivity, fun n hn => ?_⟩
  have hsplit : primeMassPrefix primeLogWeight n =
      (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) -
        primeMassPrefix (fun i => (i : ℝ)⁻¹ * powerWeight i) n := by
    simp only [primeMassPrefix, Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le n),
      sum_cons]
    rw [show primeLogWeight 0 = 0 by simp [primeLogWeight, Nat.not_prime_zero],
      zero_add, Nat.cast_zero, inv_zero, zero_mul, zero_add, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.Prime
    · simp [primeLogWeight, powerWeight, hi, vonMangoldt_apply_prime hi]
    · simp [primeLogWeight, powerWeight, hi, div_eq_mul_inv, mul_comm]
  have hm := mangoldtMass_bound (by omega : 0 < n)
  have hpow0 : 0 ≤ primeMassPrefix (fun i => (i : ℝ)⁻¹ * powerWeight i) n := by
    unfold primeMassPrefix
    exact sum_nonneg fun i _ => mul_nonneg (by positivity) (by unfold powerWeight; positivity)
  rw [hsplit, sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add hm (by rw [abs_of_nonneg hpow0]; exact hbound n hn))

end Problem34
