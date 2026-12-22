module

public import Problem34.BlockPrimes

@[expose] public section

/-!
# Product budget for a sample

The sum of the logarithms over all slots is at most a fixed multiple
of the exponential scale at the final block.
-/

namespace Problem34
open Real Finset
noncomputable section

variable {m : ℕ} {S : Type} [Fintype S]

/-- Fixed factor reserving three quarters of the scale for the large primes. -/
def blockBudget (s : ℕ) (R : ℝ) := 4 * (s + 1 : ℝ) * exp (s + 1 + 2 * R)

/-- Each successive exponential term at least doubles, so the next one covers the sum. -/
private theorem exp_sum_le {R : ℝ} (hr : 1 ≤ R) (n : ℕ) :
    ∑ i ∈ range n, exp (i * R) ≤ exp (n * R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul, exp_add]
    have ht : 2 ≤ exp R := by linarith [add_one_le_exp R]
    nlinarith [exp_pos (n * R)]

/-- Each full sample has small enough product to allow balancing primes. -/
theorem blockPrimes_product {N : ℕ} (hn : 0 < N) {R : ℝ} (hr : 1 ≤ R)
    (hb : blockBudget (Fintype.card S) R * exp (m * R) ≤ log N)
    {p : Fin m × S → ℕ} (hp : ∀ x, p x ∈ blockPrimes (Fintype.card S) R x.1) :
    ∏ x, (p x : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
  let s := Fintype.card S
  let K := exp (s + 1 + 2 * R)
  have hk : 0 < K := exp_pos _
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hpos (x) : (0 : ℝ) < p x := by exact_mod_cast (mem_primeStrip.mp (hp x)).1.pos
  rw [Real.rpow_def_of_pos hn', ← log_le_iff_le_exp (prod_pos fun x _ => hpos x),
    log_prod (fun x _ => (hpos x).ne'), Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Fin m, (s + 1 : ℝ) * K * exp (i.val * R) := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ _ : S, K * exp (i.val * R) := by
          refine sum_le_sum fun a _ => ?_
          unfold K
          rw [← exp_add, add_assoc, ← add_mul, add_comm (2 : ℝ)]
          exact (mem_primeStrip.mp (hp (i, a))).2.2
        _ ≤ _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ ≤ (s + 1 : ℝ) * K * exp (m * R) := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => exp (i * R))]
      exact mul_le_mul_of_nonneg_left (exp_sum_le hr m) (by positivity)
    _ ≤ _ := by
      change 4 * (s + 1 : ℝ) * K * exp (m * R) ≤ log N at hb
      linarith

end
end Problem34
