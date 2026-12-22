module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! The von Mangoldt reciprocal mass is `log n + O(1)`. Count a divisor `d`
once per positive multiple up to `n` in the factorial, and bound the error
from replacing `⌊n/d⌋` by `n/d` using Chebyshev's estimate for `ψ`. -/

open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction Chebyshev

namespace Problem34

/-- Expanding the logarithm of the factorial counts each divisor once per multiple. -/
private theorem log_factorial_eq_sum_multiples (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  calc
    _ = ∑ j ∈ Ioc 0 n, log (j : ℝ) := by
      rw [← prod_Ico_id_eq_factorial, ← Ico_add_one_add_one_eq_Ioc 0 n, Nat.cast_prod]
      exact Real.log_prod fun i hi => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Ico.mp hi).1)
    _ = ∑ j ∈ Ioc 0 n, ∑ d ∈ (Ioc 0 n).filter (· ∣ j), Λ d := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_Ioc.mp hj
      rw [← vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      refine ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hj'.1, (Nat.le_of_dvd hj'.1 h.1).trans hj'.2⟩,
        h.1⟩, fun h => ⟨h.2, hj'.1.ne'⟩⟩
    _ = ∑ d ∈ Ioc 0 n, ∑ j ∈ (Ioc 0 n).filter (d ∣ ·), Λ d := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The logarithm of the factorial differs from `n log n` by at most `n`. -/
private theorem log_factorial_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  refine ⟨?_, ?_⟩
  · induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hinc : (n : ℝ) * (log ((n : ℝ) + 1) - log n) ≤ 1 := by
        have h := log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hn')
        rw [log_div (by positivity) hn'.ne'] at h
        have h' : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        exact (mul_le_mul_of_nonneg_left h hn'.le).trans_eq h'
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_succ]
      nlinarith
  · calc
      log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) :=
        log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
      _ = _ := log_pow _ _

/-- The von Mangoldt reciprocal sum differs from `log n` by a uniform constant. -/
theorem mangoldtMass_bound {n : ℕ} (hn : 0 < n) :
    |(∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) - log (n : ℝ)| ≤ log 4 + 5 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor (d : ℕ) : ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have happrox (d : ℕ) : 0 ≤ (n : ℝ) / d - ((n / d : ℕ) : ℝ) ∧
      (n : ℝ) / d - ((n / d : ℕ) : ℝ) ≤ 1 := by
    rw [← hfloor]
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le (by positivity))
    · linarith [Nat.lt_floor_add_one ((n : ℝ) / (d : ℝ))]
  let mass := ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)
  have herror : (n : ℝ) * mass - log (n.factorial : ℝ) =
      ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d - ((n / d : ℕ) : ℝ)) := by
    dsimp only [mass]
    rw [log_factorial_eq_sum_multiples, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have hlo : 0 ≤ (n : ℝ) * mass - log (n.factorial : ℝ) := by
    rw [herror]
    exact sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg (happrox d).1
  have hhi : (n : ℝ) * mass - log (n.factorial : ℝ) ≤ (log 4 + 4) * n := by
    rw [herror]
    refine le_trans ?_ (Chebyshev.psi_le_const_mul_self (x := n) hn'.le)
    simp only [Chebyshev.psi, Nat.floor_natCast]
    exact sum_le_sum fun d _ => by
      simpa using mul_le_mul_of_nonneg_left (happrox d).2 vonMangoldt_nonneg
  obtain ⟨hfaclo, hfachi⟩ := log_factorial_bounds hn
  have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  change |mass - log (n : ℝ)| ≤ _
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hn' <;> nlinarith

end Problem34
