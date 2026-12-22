module

public import Problem34.PrimeLogMass

@[expose] public section

/-! Abel summation removes the prime logarithm. The logarithmic increment
lies between the left and right endpoint approximations, whose summed
difference is bounded by a telescoping reciprocal logarithm. -/

open Finset Real

namespace Problem34

/-- Bound a logarithmic increment by the two endpoint approximations. -/
private theorem log_difference_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (a⁻¹ - b⁻¹) ≤ log b - log a ∧ log b - log a ≤ b * (a⁻¹ - b⁻¹) := by
  rw [← log_div hb.ne' ha.ne', mul_sub, mul_sub, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne']
  simpa only [← div_eq_mul_inv, inv_div] using
    And.intro (one_sub_inv_le_log_of_pos (div_pos hb ha)) (log_le_sub_one_of_pos (div_pos hb ha))

/-- Remove the prime logarithm by multiplying by its reciprocal. -/
private theorem reciprocal_prime_eq_weighted (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, 1 / (p : ℝ)) =
      primeMassPrefix (fun i => (log (i : ℝ))⁻¹ * primeLogWeight i) n := by
  rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter, primeMassPrefix,
    Nat.range_succ_eq_Icc_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.Prime
  · have hl : log (i : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hi.one_lt)).ne'
    simp only [primeLogWeight, if_pos hi]
    field_simp
  · simp [primeLogWeight, hi]

/-- Mertens' reciprocal prime estimate with a constant uniform in the upper endpoint. -/
theorem primeReciprocalMass_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ Nat.primesLE n, 1 / (p : ℝ)) - log (log (n : ℝ))| ≤ C := by
  obtain ⟨C, hC, hlogMass⟩ := primeLogMass_bound
  let l (i : ℕ) := log (i : ℝ)
  let f (i : ℕ) := (l i)⁻¹
  let A := primeMassPrefix primeLogWeight
  let δ (i : ℕ) := f i - f (i + 1)
  have hl (i : ℕ) (hi : 2 ≤ i) : 0 < l i := log_pos (by exact_mod_cast (show 1 < i by omega))
  have hlmono {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) : l i ≤ l j :=
    log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hf (i : ℕ) (hi : 2 ≤ i) : 0 ≤ f i := (inv_pos.mpr (hl i hi)).le
  have hδ (i : ℕ) (hi : 2 ≤ i) : 0 ≤ δ i :=
    sub_nonneg.mpr (inv_anti₀ (hl i hi) (hlmono hi i.le_succ))
  have hδsum (n : ℕ) (hn : 2 ≤ n) : ∑ i ∈ Ico 2 n, δ i ≤ f 2 := by
    change (∑ i ∈ Ico 2 n, (f i - f (i + 1))) ≤ f 2
    rw [primeMass_sum_differences f hn]
    exact sub_le_self _ (hf n hn)
  refine ⟨f 2 * C + f 2 + f 2 * C + |1 - log (l 2)|, by positivity [hf 2 le_rfl],
    fun n hn => ?_⟩
  let M := ∑ i ∈ Ico 2 n, δ i * l i
  let E := ∑ i ∈ Ico 2 n, δ i * (A i - l i)
  have heq : (∑ p ∈ Nat.primesLE n, 1 / (p : ℝ)) = f n * A n + M + E := by
    rw [reciprocal_prime_eq_weighted, primeMassPrefix_mul]
    change f n * A n + (∑ i ∈ range n, δ i * A i) = _
    rw [primeMass_sum_range_eq_Ico_two hn]
    · dsimp only [M, E]
      rw [add_assoc, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
    · simp [A, primeMassPrefix, primeLogWeight, Nat.not_prime_zero]
    · simp [A, primeMassPrefix, primeLogWeight, Nat.not_prime_zero, Nat.not_prime_one,
        sum_range_succ]
  have hboundary : |f n * A n - 1| ≤ f 2 * C := by
    have hfn : f n * l n = 1 := inv_mul_cancel₀ (hl n hn).ne'
    have he : f n * A n - 1 = f n * (A n - l n) := by rw [mul_sub, hfn]
    rw [he, abs_mul, abs_of_nonneg (hf n hn)]
    exact mul_le_mul (inv_anti₀ (hl 2 le_rfl) (hlmono le_rfl hn)) (hlogMass n hn)
      (abs_nonneg _) (hf 2 le_rfl)
  have herror : |E| ≤ f 2 * C := by
    calc
      _ ≤ ∑ i ∈ Ico 2 n, |δ i * (A i - l i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico 2 n, δ i * C := by
        refine sum_le_sum fun i hi => ?_
        have hi' := (mem_Ico.mp hi).1
        rw [abs_mul, abs_of_nonneg (hδ i hi')]
        exact mul_le_mul_of_nonneg_left (hlogMass i hi') (hδ i hi')
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hδsum n hn) hC
  have hstep (i : ℕ) (hi : 2 ≤ i) :
      δ i * l i ≤ log (l (i + 1)) - log (l i) ∧
      log (l (i + 1)) - log (l i) ≤ δ i * (l i + 1) := by
    have hi' : 2 ≤ i + 1 := by omega
    obtain ⟨hlo, hhi⟩ := log_difference_bounds (hl i hi) (hl (i + 1) hi')
    have hb : l (i + 1) ≤ l i + 1 := by
      have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have hdouble : ((i + 1 : ℕ) : ℝ) ≤ i * (2 : ℝ) := by push_cast; linarith
      refine (log_le_log (by positivity) hdouble).trans ?_
      rw [log_mul (by positivity) (by norm_num)]
      exact add_le_add le_rfl (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hhi' := hhi.trans (mul_le_mul_of_nonneg_right hb (hδ i hi))
    exact ⟨by simpa [δ, f, mul_comm] using hlo, by simpa [δ, f, mul_comm] using hhi'⟩
  have hlogsum : (∑ i ∈ Ico 2 n, (log (l (i + 1)) - log (l i))) = log (l n) - log (l 2) := by
    exact sum_Ico_sub (fun i => log (l i)) hn
  have hmain : |M - (log (l n) - log (l 2))| ≤ f 2 := by
    have hlo : M ≤ log (l n) - log (l 2) := by
      rw [← hlogsum]
      exact sum_le_sum fun i hi => (hstep i (mem_Ico.mp hi).1).1
    have hhi : log (l n) - log (l 2) ≤ M + f 2 := by
      rw [← hlogsum]
      calc
        _ ≤ ∑ i ∈ Ico 2 n, δ i * (l i + 1) :=
          sum_le_sum fun i hi => (hstep i (mem_Ico.mp hi).1).2
        _ = M + ∑ i ∈ Ico 2 n, δ i := by simp [M, mul_add, sum_add_distrib]
        _ ≤ _ := add_le_add (le_refl _) (hδsum n hn)
    exact abs_le.mpr ⟨by linarith, by linarith [hf 2 le_rfl]⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp hboundary
  obtain ⟨h₃, h₄⟩ := abs_le.mp herror
  obtain ⟨h₅, h₆⟩ := abs_le.mp hmain
  rw [heq]
  change |f n * A n + M + E - log (l n)| ≤ _
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (1 - log (l 2))], by linarith [le_abs_self (1 - log (l 2))]⟩

end Problem34
