module

public import Problem34.BalanceScale
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! Size, forbiddenness and prime recovery for balanced tuples. -/

namespace Problem34

open Finset Real
open scoped BigOperators

variable {S : Type*} [Fintype S] {k q : ℕ}

/-- The balancing prime in label `j` has the extra exponent exactly in its own row. -/
theorem factorization_balancedTuple_large (c : S → Fin k → ℕ) {p : S → ℕ} {P : Fin k → ℕ}
    (hp : ∀ s, (p s).Prime) (hP : ∀ j, (P j).Prime) (hPinj : Function.Injective P)
    (hsep : ∀ s j, p s ≠ P j) (i j : Fin k) :
    (balancedTuple q c p P i).factorization (P j) = if i = j then q + 1 else 1 := by
  classical
  rw [factorization_balancedTuple c hp hP]
  have hsmall : (∑ s, if P j = p s then 1 + c s i else 0) = 0 := by
    exact sum_eq_zero fun s _ => if_neg (Ne.symm (hsep s j))
  rw [hsmall, zero_add]
  simp only [hPinj.eq_iff, sum_ite_eq, mem_univ, if_true]
  by_cases h : i = j
  · subst i
    simp [Nat.add_comm]
  · simp [h, Ne.symm h]

/-- A small prime's exponent recovers its pattern coefficient in each row. -/
theorem factorization_balancedTuple_small (c : S → Fin k → ℕ) {p : S → ℕ} {P : Fin k → ℕ}
    (hp : ∀ s, (p s).Prime) (hP : ∀ j, (P j).Prime) (hpinj : Function.Injective p)
    (hsep : ∀ s j, p s ≠ P j) (i : Fin k) (s : S) :
    (balancedTuple q c p P i).factorization (p s) = 1 + c s i := by
  classical
  rw [factorization_balancedTuple c hp hP]
  have hbig : (∑ j, if p s = P j then 1 else 0) = 0 := sum_eq_zero fun j _ => if_neg (hsep s j)
  rw [hbig, add_zero, if_neg (hsep s i), add_zero]
  simp only [hpinj.eq_iff, sum_ite_eq, mem_univ, if_true]

/-- Every constructed row has exactly the union of the small and large prime supports. -/
theorem factorization_balancedTuple_pos_iff (c : S → Fin k → ℕ) {p : S → ℕ} {P : Fin k → ℕ}
    (hp : ∀ s, (p s).Prime) (hP : ∀ j, (P j).Prime)
    (hpinj : Function.Injective p) (hPinj : Function.Injective P)
    (hsep : ∀ s j, p s ≠ P j) (i : Fin k) (r : ℕ) :
    0 < (balancedTuple q c p P i).factorization r ↔ r ∈ Set.range p ∪ Set.range P := by
  constructor
  · intro h
    by_contra hnot
    have hsmall (s : S) : r ≠ p s := fun h => hnot (Or.inl ⟨s, h.symm⟩)
    have hbig (j : Fin k) : r ≠ P j := fun h => hnot (Or.inr ⟨j, h.symm⟩)
    simp [factorization_balancedTuple c hp hP, hsmall, hbig] at h
  · rintro (⟨s, rfl⟩ | ⟨j, rfl⟩)
    · rw [factorization_balancedTuple_small c hp hP hpinj hsep]
      omega
    · rw [factorization_balancedTuple_large c hp hP hPinj hsep]
      split <;> omega

/-- Distinct balancing primes force distinct rows, so a balanced tuple is forbidden. -/
theorem forbidden_balancedTuple {c : S → Fin k → ℕ} {p : S → ℕ} {P : Fin k → ℕ}
    (hq : 0 < q) (hc : ∀ s, ∑ i, c s i = q) (hp : ∀ s, (p s).Prime)
    (hP : ∀ j, (P j).Prime) (hPinj : Function.Injective P) (hsep : ∀ s j, p s ≠ P j) :
    Forbidden .distinct (k + q) (balancedTuple q c p P) := by
  refine ⟨⟨_, prod_balancedTuple p P hc⟩, ?_⟩
  intro i j h
  by_contra hne
  have hfac := congrArg (fun n : ℕ => n.factorization (P i)) h
  rw [factorization_balancedTuple_large c hp hP hPinj hsep,
    factorization_balancedTuple_large c hp hP hPinj hsep, if_pos rfl, if_neg (Ne.symm hne)] at hfac
  omega

/-- Balancing primes within a factor of eight put all rows in the stated multiplicative interval. -/
theorem balancedTuple_bounds {c : S → Fin k → ℕ} {p : S → ℕ} {P : Fin k → ℕ} {N : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hp : ∀ s, 0 < p s) (hc : ∀ s, ∑ i, c s i = q)
    (hLo : ∀ j, balanceScale q c p N j / 8 ≤ (P j : ℝ))
    (hHi : ∀ j, (P j : ℝ) ≤ balanceScale q c p N j) (i : Fin k) :
    N ^ (k + q) / 8 ^ (k + q) ≤ (balancedTuple q c p P i : ℝ) ∧
      (balancedTuple q c p P i : ℝ) ≤ N ^ (k + q) := by
  let Q := balanceScale q c p N
  have hQ (j : Fin k) : 0 < Q j := balanceScale_pos q c p N j
  have htarget : (smallPrimeRow c p i : ℝ) * (∏ j, Q j) * Q i ^ q = N ^ (k + q) :=
    smallPrimeRow_mul_balanceScale hN hq hp hc i
  have hlow (j : Fin k) : 0 ≤ Q j / 8 := div_nonneg (hQ j).le (by norm_num)
  have hs : 0 ≤ (smallPrimeRow c p i : ℝ) := by positivity
  have hprodLo : (∏ j, Q j / 8) ≤ ∏ j, (P j : ℝ) :=
    Finset.prod_le_prod₀ (fun j _ => hlow j) (fun j _ => hLo j)
  have hprodHi : (∏ j, (P j : ℝ)) ≤ ∏ j, Q j :=
    Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (P j)) (fun j _ => hHi j)
  simp only [balancedTuple, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  constructor
  · calc
      _ = (smallPrimeRow c p i : ℝ) * (∏ j, Q j / 8) * (Q i / 8) ^ q := by
        rw [← htarget, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow, pow_add]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg' (mul_le_mul_of_nonneg_left hprodLo hs)
          (pow_le_pow_left₀ (hlow i) (hLo i) q) (pow_nonneg (hlow i) q)
          (mul_nonneg hs (prod_nonneg fun j _ => Nat.cast_nonneg (P j)))
  · rw [← htarget]
    exact mul_le_mul_of_nonneg' (mul_le_mul_of_nonneg_left hprodHi hs)
      (pow_le_pow_left₀ (Nat.cast_nonneg (P i)) (hHi i) q) (pow_nonneg (Nat.cast_nonneg (P i)) q)
      (mul_nonneg hs (prod_nonneg fun j _ => (hQ j).le))

end Problem34
