module

public import Problem34.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Balancing primes and forbidden tuples

Small primes use exponents `1 + c s i` in row `i`. Every balancing prime has exponent
one in every row, with an additional `q` in its labelled row. The factorisation formulas
record the complete prime supports and their multiplicities for comparing constructions.
-/

namespace Problem34

open Finset
open scoped BigOperators

variable {S : Type*} [Fintype S] {k q : ℕ}

/-- The small-prime contribution to row `i`. -/
def smallPrimeRow (c : S → Fin k → ℕ) (p : S → ℕ) (i : Fin k) : ℕ :=
  ∏ s, p s ^ (1 + c s i)

/-- The row obtained by putting the extra `q` powers on its own balancing prime. -/
def balancedTuple (q : ℕ) (c : S → Fin k → ℕ) (p : S → ℕ) (P : Fin k → ℕ) (i : Fin k) : ℕ :=
  smallPrimeRow c p i * (∏ j, P j) * P i ^ q

/-- Every small-prime row is positive when each prime is positive. -/
theorem smallPrimeRow_pos (c : S → Fin k → ℕ) {p : S → ℕ} (hp : ∀ s, 0 < p s) (i : Fin k) :
    0 < smallPrimeRow c p i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (hp s).ne')

/-- A row in a balanced tuple is positive when all selected primes are positive. -/
theorem balancedTuple_pos (c : S → Fin k → ℕ) {p : S → ℕ} {P : Fin k → ℕ}
    (hp : ∀ s, 0 < p s) (hP : ∀ j, 0 < P j) (i : Fin k) : 0 < balancedTuple q c p P i :=
  Nat.mul_pos (Nat.mul_pos (smallPrimeRow_pos c hp i)
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (hP j).ne')))
    (pow_pos (hP i) _)

/-- The product of small-prime rows is the `(k+q)`th power of the product of small primes. -/
theorem prod_smallPrimeRow {c : S → Fin k → ℕ} (p : S → ℕ) (hc : ∀ s, ∑ i, c s i = q) :
    ∏ i, smallPrimeRow c p i = (∏ s, p s) ^ (k + q) := by
  unfold smallPrimeRow
  rw [prod_comm, ← prod_pow]
  refine prod_congr rfl fun s _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, sum_add_distrib, hc]
  simp

/-- The product of the balanced tuple has the required perfect-power representation. -/
theorem prod_balancedTuple {c : S → Fin k → ℕ} (p : S → ℕ) (P : Fin k → ℕ)
    (hc : ∀ s, ∑ i, c s i = q) :
    ∏ i, balancedTuple q c p P i = ((∏ s, p s) * (∏ j, P j)) ^ (k + q) := by
  unfold balancedTuple
  rw [prod_mul_distrib, prod_mul_distrib, prod_smallPrimeRow p hc, prod_const, card_univ,
    Fintype.card_fin, prod_pow, mul_assoc, ← pow_add, mul_pow]

private theorem factorization_prime_pow_apply {p : ℕ} (hp : p.Prime) (n r : ℕ) :
    (p ^ n).factorization r = if r = p then n else 0 := by
  rw [hp.factorization_pow]
  simpa only [eq_comm (a := p)] using (Finsupp.single_apply (a := p) (a' := r) (b := n))

/-- Prime exponents in each small-prime row are sums over the matching slots. -/
theorem factorization_smallPrimeRow (c : S → Fin k → ℕ) {p : S → ℕ}
    (hp : ∀ s, (p s).Prime) (i : Fin k) (r : ℕ) :
    (smallPrimeRow c p i).factorization r = ∑ s, if r = p s then 1 + c s i else 0 := by
  rw [smallPrimeRow, Nat.factorization_prod_apply (fun s _ => pow_ne_zero _ (hp s).ne_zero)]
  exact sum_congr rfl fun s _ => factorization_prime_pow_apply (hp s) _ _

/-- Prime exponents in a balanced tuple are given by the small slots and balancing labels. -/
theorem factorization_balancedTuple (c : S → Fin k → ℕ) {p : S → ℕ} {P : Fin k → ℕ}
    (hp : ∀ s, (p s).Prime) (hP : ∀ j, (P j).Prime) (i : Fin k) (r : ℕ) :
    (balancedTuple q c p P i).factorization r =
      (∑ s, if r = p s then 1 + c s i else 0) +
        (∑ j, if r = P j then 1 else 0) + (if r = P i then q else 0) := by
  have hs := (smallPrimeRow_pos c (fun s => (hp s).pos) i).ne'
  have hbig : (∏ j, P j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hP j).ne_zero
  have hlast : P i ^ q ≠ 0 := pow_ne_zero _ (hP i).ne_zero
  rw [balancedTuple, Nat.factorization_mul (mul_ne_zero hs hbig) hlast,
    Nat.factorization_mul hs hbig, Finsupp.add_apply, Finsupp.add_apply,
    factorization_smallPrimeRow c hp, factorization_prime_pow_apply (hP i),
    Nat.factorization_prod_apply (fun j _ => (hP j).ne_zero)]
  congr 1
  congr 1
  exact sum_congr rfl fun j _ => by
    simpa only [pow_one] using factorization_prime_pow_apply (hP j) 1 r

end Problem34
