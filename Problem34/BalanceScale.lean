module

public import Problem34.BalanceRows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit balancing scales

Solve the row equations by taking `log Q_i = log N + (log P - log S_i)/q`, where
`P` is the product of the small primes and `S_i` is their contribution in row `i`.
-/

namespace Problem34

open Finset Real
open scoped BigOperators

noncomputable section

variable {S : Type*} [Fintype S] {k q : ℕ}

/-- The target scale for the balancing prime in row `i`. -/
def balanceScale (q : ℕ) (c : S → Fin k → ℕ) (p : S → ℕ) (N : ℝ) (i : Fin k) : ℝ :=
  exp (log N + (log (∏ s, (p s : ℝ)) - log (smallPrimeRow c p i)) / q)

/-- Balancing scales are strictly positive. -/
theorem balanceScale_pos (q : ℕ) (c : S → Fin k → ℕ) (p : S → ℕ) (N : ℝ) (i : Fin k) :
    0 < balanceScale q c p N i := exp_pos _

private theorem log_prod_smallPrimeRow {c : S → Fin k → ℕ} {p : S → ℕ} (hp : ∀ s, 0 < p s)
    (hc : ∀ s, ∑ i, c s i = q) :
    (∑ i, log (smallPrimeRow c p i)) = (k + q : ℝ) * log (∏ s, (p s : ℝ)) := by
  rw [← log_prod (fun i _ => (by exact_mod_cast (smallPrimeRow_pos c hp i).ne' :
    (smallPrimeRow c p i : ℝ) ≠ 0)), ← Nat.cast_prod, prod_smallPrimeRow p hc, Nat.cast_pow,
    Nat.cast_prod, log_pow, Nat.cast_add]

/-- The product of the balancing scales has the exact small-prime correction factor. -/
theorem prod_balanceScale {c : S → Fin k → ℕ} {p : S → ℕ} {N : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hp : ∀ s, 0 < p s) (hc : ∀ s, ∑ i, c s i = q) :
    ∏ i, balanceScale q c p N i = N ^ k / ∏ s, (p s : ℝ) := by
  have hP : 0 < ∏ s, (p s : ℝ) := prod_pos fun s _ => by exact_mod_cast hp s
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply log_injOn_pos (prod_pos fun i _ => balanceScale_pos q c p N i)
    (div_pos (pow_pos hN _) hP)
  rw [log_prod (fun i _ => (balanceScale_pos q c p N i).ne'),
    log_div (pow_ne_zero _ hN.ne') hP.ne', log_pow]
  simp only [balanceScale, log_exp, sum_add_distrib, div_eq_mul_inv, ← sum_mul,
    sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    log_prod_smallPrimeRow hp hc]
  field_simp
  ring

/-- At their target scales the rows have exactly the same value `N^(k+q)`. -/
theorem smallPrimeRow_mul_balanceScale {c : S → Fin k → ℕ} {p : S → ℕ} {N : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hp : ∀ s, 0 < p s) (hc : ∀ s, ∑ i, c s i = q) (i : Fin k) :
    (smallPrimeRow c p i : ℝ) * (∏ j, balanceScale q c p N j) * balanceScale q c p N i ^ q =
      N ^ (k + q) := by
  have hs : (0 : ℝ) < smallPrimeRow c p i := by exact_mod_cast smallPrimeRow_pos c hp i
  have hP : 0 < ∏ s, (p s : ℝ) := prod_pos fun s _ => by exact_mod_cast hp s
  have hQ := balanceScale_pos q c p N i
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [prod_balanceScale hN hq hp hc]
  have hdiv := div_pos (pow_pos hN k) hP
  apply log_injOn_pos (mul_pos (mul_pos hs hdiv) (pow_pos hQ _)) (pow_pos hN _)
  rw [log_mul (mul_ne_zero hs.ne' hdiv.ne') (pow_ne_zero _ hQ.ne'), log_mul hs.ne' hdiv.ne',
    log_div (pow_ne_zero _ hN.ne') hP.ne', log_pow, log_pow, log_pow]
  simp only [balanceScale, log_exp, Nat.cast_add]
  field_simp
  ring

/-- The simple product bounds on the small-prime contributions. -/
theorem smallPrimeRow_bounds {c : S → Fin k → ℕ} {p : S → ℕ}
    (hp : ∀ s, 0 < p s) (hc : ∀ s, ∑ i, c s i = q) (i : Fin k) :
    (∏ s, p s) ≤ smallPrimeRow c p i ∧ smallPrimeRow c p i ≤ (∏ s, p s) ^ (q + 1) := by
  unfold smallPrimeRow
  constructor
  · exact prod_le_prod' fun s _ => Nat.le_self_pow (by omega) _
  · rw [← prod_pow]
    refine prod_le_prod' fun s _ => ?_
    have h : c s i ≤ q := by
      rw [← hc s]
      exact single_le_sum (fun j _ => Nat.zero_le (c s j)) (mem_univ i)
    exact Nat.pow_le_pow_right (hp s) (by omega)

/-- All balancing scales lie between `N` divided by the small-prime product and `N`. -/
theorem balanceScale_bounds {c : S → Fin k → ℕ} {p : S → ℕ} {N : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hp : ∀ s, 0 < p s) (hc : ∀ s, ∑ i, c s i = q) (i : Fin k) :
    N / (∏ s, (p s : ℝ)) ≤ balanceScale q c p N i ∧ balanceScale q c p N i ≤ N := by
  have hs : (0 : ℝ) < smallPrimeRow c p i := by exact_mod_cast smallPrimeRow_pos c hp i
  have hP : 0 < ∏ s, (p s : ℝ) := prod_pos fun s _ => by exact_mod_cast hp s
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h₀, h₁⟩ := smallPrimeRow_bounds hp hc i
  have hl : log (∏ s, (p s : ℝ)) ≤ log (smallPrimeRow c p i) :=
    log_le_log hP (by exact_mod_cast h₀)
  have hu : log (smallPrimeRow c p i) ≤ (q + 1 : ℝ) * log (∏ s, (p s : ℝ)) := by
    have hcast : (smallPrimeRow c p i : ℝ) ≤ (∏ s, (p s : ℝ)) ^ (q + 1) := by exact_mod_cast h₁
    have hb := log_le_log hs hcast
    simpa only [log_pow, Nat.cast_add, Nat.cast_one] using hb
  unfold balanceScale
  constructor
  · rw [← exp_log (div_pos hN hP), log_div hN.ne' hP.ne', exp_le_exp]
    have h : -log (∏ s, (p s : ℝ)) ≤
        (log (∏ s, (p s : ℝ)) - log (smallPrimeRow c p i)) / q := by
      apply (le_div_iff₀ hq').mpr
      nlinarith only [hu]
    linarith
  · refine (exp_le_exp.mpr ?_).trans_eq (exp_log hN)
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hq'.le)

end

end Problem34
