module

public import Problem34.Hit
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

/-!
# A finite box of exponent vectors

Extending by zero outside `P` gives an injective encoding of a finite product
of ranges. This gives the factored weight and accommodates all positive integers
up to `n` when `P` contains the primes up to `n` and each exponent is at most `n`.
-/

open Finset Real
namespace Problem34
noncomputable section
open scoped Classical

/-- All exponent vectors supported in P, with each exponent at most m. -/
def exponentBox (P : Finset ℕ) (m : ℕ) : Finset (ℕ → ℕ) :=
  (P.pi (fun _ => range (m + 1))).image fun f p => if h : p ∈ P then f p h else 0

/-- Membership is given by separate bounds on the coordinates. -/
theorem mem_exponentBox {P : Finset ℕ} {m : ℕ} {e : ℕ → ℕ} :
    e ∈ exponentBox P m ↔ (∀ p ∈ P, e p ≤ m) ∧ (∀ p ∉ P, e p = 0) := by
  rw [exponentBox, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun p hp => by simpa [hp] using Nat.le_of_lt_succ (mem_range.mp (mem_pi.mp hf p hp)),
      fun p hp => by simp [hp]⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun p _ => e p, mem_pi.mpr fun p hp => mem_range.mpr (Nat.lt_succ_of_le (h₁ p hp)), ?_⟩
    funext p
    by_cases hp : p ∈ P <;> simp [hp, h₂]

/-- The box sum factors exactly as a finite Euler product. -/
theorem box_weight (P : Finset ℕ) (m k q : ℕ) (B : ℝ) :
    (∑ e ∈ exponentBox P m, exp (-vectorCost k q B P e)) =
      ∏ p ∈ P, ∑ j ∈ range (m + 1), exp (-primeCost k q B p j) := by
  rw [prod_sum, exponentBox, sum_image]
  · refine sum_congr rfl fun f _ => ?_
    rw [vectorCost, ← sum_neg_distrib, Real.exp_sum, ← prod_attach]
    exact prod_congr rfl fun p _ => by simp [p.property]
  · intro f _ g _ h
    funext p hp
    simpa [hp] using congrFun h p

/-- Every positive integer in the interval has its prime factors on the prime list. -/
theorem primes_cover {a n : ℕ} (ha : a ∈ Icc 1 n) :
    a.primeFactors ⊆ Nat.primesLE n := by
  intro p hp
  obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨ha, hn⟩ := mem_Icc.mp ha
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hd).trans hn, h⟩

/-- Every integer in the interval has an exponent vector in the finite box. -/
theorem factorization_mem_box {a n : ℕ} (ha : a ∈ Icc 1 n) :
    (fun p => a.factorization p) ∈ exponentBox (Nat.primesLE n) n := by
  refine mem_exponentBox.mpr ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [Nat.factorization_def _ (Nat.mem_primesLE.mp hp).2]
    exact (Nat.padicValNat_le_self a).trans (mem_Icc.mp ha).2
  · by_contra h
    exact hp (primes_cover ha (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]))

/-- Exponent vectors encode all positive integers injectively. -/
theorem factorization_injOn {S : Finset ℕ} {n : ℕ} (hs : S ⊆ Icc 1 n) :
    Set.InjOn (fun a : ℕ => fun p => a.factorization p) S := by
  intro a ha b hb he
  exact Nat.eq_of_factorization_eq (Nat.ne_of_gt (mem_Icc.mp (hs ha)).1)
    (Nat.ne_of_gt (mem_Icc.mp (hs hb)).1) (congrFun he)

end
end Problem34
