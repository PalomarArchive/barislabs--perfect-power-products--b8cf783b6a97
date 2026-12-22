module

public import Problem34.BalanceChoices
public import Problem34.BalanceTuple

@[expose] public section

/-! The balanced forbidden tuple associated with an injective prime choice. -/

namespace Problem34

open Finset Real
open scoped BigOperators

variable {S : Type*} [Fintype S] {k q : ℕ}

/-- The small primes and balancing primes lie on opposite sides of `N^(1/4)`. -/
theorem balanceChoices_separation {c : S → Fin k → ℕ} {p : S → ℕ} {P : Fin k → ℕ} {N : ℕ}
    (hN : 81 ≤ N) (hq : 0 < q) (hp : ∀ s, (p s).Prime) (hc : ∀ s, ∑ i, c s i = q)
    (hprod : (∏ s, (p s : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hP : P ∈ balanceChoices (balanceScale q c p N)) :
    (∀ s, (p s : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) ∧
      ∀ j, (N : ℝ) ^ (1 / 4 : ℝ) < (P j : ℝ) := by
  have hNr : (81 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  have hprod' : 0 < ∏ s, p s := Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mpr fun s _ => (hp s).ne_zero)
  constructor
  · intro s
    have h := Nat.le_of_dvd hprod' (dvd_prod_of_mem p (mem_univ s))
    exact (by exact_mod_cast h : (p s : ℝ) ≤ ∏ s, (p s : ℝ)).trans hprod
  · intro j
    have hwin := (mem_balancingPrimes (balanceScale_pos q c p N j).le).mp
      ((mem_balanceChoices.mp hP).1 j)
    have hscale := (balanceScale_power_bounds hN' hq (fun s => (hp s).pos) hc hprod j).1
    have hs : (8 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← sqrt_eq_rpow]
      exact (lt_sqrt (by norm_num)).mpr (by linarith)
    have hsep : (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) / 8 := by
      apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      calc
        _ < (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hs (rpow_pos_of_pos hN' _)
        _ = _ := by rw [← rpow_add hN']; congr 1; norm_num
    exact (hsep.trans_le (div_le_div_of_nonneg_right hscale (by norm_num))).trans hwin.2.1

/-- Every injective balancing choice supplies a forbidden tuple in `[1,N^(k+q)]`. -/
theorem balancedTuple_of_choice {c : S → Fin k → ℕ} {p : S → ℕ} {P : Fin k → ℕ} {N : ℕ}
    (hN : 81 ≤ N) (hq : 0 < q) (hp : ∀ s, (p s).Prime) (hc : ∀ s, ∑ i, c s i = q)
    (hprod : (∏ s, (p s : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hP : P ∈ balanceChoices (balanceScale q c p N)) :
    Forbidden .distinct (k + q) (balancedTuple q c p P) ∧
      (∀ i, balancedTuple q c p P i ∈ Finset.Icc 1 (N ^ (k + q))) ∧
      (∀ i, (N : ℝ) ^ (k + q) / 8 ^ (k + q) ≤ (balancedTuple q c p P i : ℝ) ∧
        (balancedTuple q c p P i : ℝ) ≤ (N : ℝ) ^ (k + q)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hwin (j : Fin k) := (mem_balancingPrimes (balanceScale_pos q c p N j).le).mp
    ((mem_balanceChoices.mp hP).1 j)
  obtain ⟨hsmall, hlarge⟩ := balanceChoices_separation hN hq hp hc hprod hP
  have hsep (s : S) (j : Fin k) : p s ≠ P j := by
    have h := (hsmall s).trans_lt (hlarge j)
    exact_mod_cast h.ne
  have hb := balancedTuple_bounds hN' hq (fun s => (hp s).pos) hc (fun j => (hwin j).2.1.le)
    (fun j => (hwin j).2.2)
  refine ⟨forbidden_balancedTuple hq hc hp (fun j => (hwin j).1)
    (mem_balanceChoices.mp hP).2 hsep, ?_, hb⟩
  intro i
  refine Finset.mem_Icc.mpr ⟨balancedTuple_pos c (fun s => (hp s).pos)
    (fun j => (hwin j).1.pos) i, ?_⟩
  exact_mod_cast (hb i).2

end Problem34
