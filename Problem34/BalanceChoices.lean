module

public import Problem34.BalanceScale
public import Problem34.BalancePrimeInterval
public import Problem34.Samples
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Counting labelled choices of balancing primes

Reserve half of each interval's lower bound to exclude previous choices. A lower
bound on every scale gives a single cutoff before introducing the small-prime slots.
-/

namespace Problem34

open Finset Filter Real
open scoped BigOperators Topology

noncomputable section

variable {S : Type*} [Fintype S] {k q : ℕ}

/-- All injective labelled choices in the prescribed balancing intervals. -/
def balanceChoices (Q : Fin k → ℝ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun i => balancingPrimes (Q i)).filter Function.Injective

/-- Membership requires all interval conditions and distinctness. -/
theorem mem_balanceChoices {Q : Fin k → ℝ} {P : Fin k → ℕ} :
    P ∈ balanceChoices Q ↔ (∀ j, P j ∈ balancingPrimes (Q j)) ∧ Function.Injective P := by
  classical
  simp [balanceChoices, Fintype.mem_piFinset]

/-- Sequential distinct choices give the product lower bound for a balancing box. -/
theorem prod_le_card_balanceChoices {Q : Fin k → ℝ} (b : Fin k → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hcard : ∀ i, b i + k ≤ (balancingPrimes (Q i)).card) :
    ∏ i, b i ≤ (balanceChoices Q).card := by
  obtain ⟨E, hE, hcardE⟩ := exists_distinct_samples (fun i => balancingPrimes (Q i))
    (fun _ _ => 1) b (by simp) hb (by
      intro i D hD
      have hD' : (D.card : ℝ) ≤ k := by
        exact_mod_cast (show D.card ≤ k by simpa using hD.le)
      have h := (Nat.cast_le (α := ℝ)).mpr
        (card_le_card_sdiff_add_card (s := balancingPrimes (Q i)) (t := D))
      rw [Nat.cast_add] at h
      simp only [sum_const, nsmul_eq_mul, mul_one]
      linarith [hcard i])
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at hcardE
  refine hcardE.trans ?_
  exact_mod_cast (card_le_card fun u hu => mem_balanceChoices.mpr (hE u hu))

/-- The product of the individual cardinalities bounds the choices from above. -/
theorem card_balanceChoices_le (Q : Fin k → ℝ) :
    (balanceChoices Q).card ≤ ∏ i, (balancingPrimes (Q i)).card := by
  classical
  rw [← Fintype.card_piFinset]
  exact card_le_card fun _ h => Fintype.mem_piFinset.mpr (mem_balanceChoices.mp h).1

private theorem eventually_balancing_half_gt (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (k : ℝ) ≤ log 2 / 8 * x / log x := by
  have hc : 0 < log 2 / 8 := div_pos (log_pos (by norm_num)) (by norm_num)
  have hl : Tendsto (fun x : ℝ => k * (log x / x)) atTop (𝓝 0) := by
    simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (k : ℝ)
  filter_upwards [(tendsto_order.mp hl).2 _ hc, eventually_gt_atTop (1 : ℝ)] with x h hx
  rw [← mul_div_assoc] at h
  exact (le_div_iff₀ (log_pos hx)).mpr ((div_lt_iff₀ (zero_lt_one.trans hx)).mp h).le

/-- A small-prime product at most `N^(1/4)` puts all scales in `[N^(3/4),N]`. -/
theorem balanceScale_power_bounds {c : S → Fin k → ℕ} {p : S → ℕ} {N : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hp : ∀ s, 0 < p s) (hc : ∀ s, ∑ i, c s i = q)
    (hprod : (∏ s, (p s : ℝ)) ≤ N ^ (1 / 4 : ℝ)) (i : Fin k) :
    N ^ (3 / 4 : ℝ) ≤ balanceScale q c p N i ∧ balanceScale q c p N i ≤ N := by
  have h := balanceScale_bounds hN hq hp hc i
  have hp' : 0 < ∏ s, (p s : ℝ) := prod_pos fun s _ => by exact_mod_cast hp s
  refine ⟨le_trans ?_ h.1, h.2⟩
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, rpow_sub hN, rpow_one]
  exact div_le_div_of_nonneg_left hN.le hp' hprod

/-- One cutoff works for all finite slot types, including types depending on `N`. -/
theorem balanceChoices_card_bounds_uniform (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {T : Type*} [Fintype T] {q : ℕ} {c : T → Fin k → ℕ} {p : T → ℕ},
      0 < q → (∀ s, 0 < p s) → (∀ s, ∑ i, c s i = q) →
      (∏ s, (p s : ℝ)) ≤ N ^ (1 / 4 : ℝ) →
      (log 2 / 8) ^ k * (N ^ k / ((∏ s, (p s : ℝ)) * (log N) ^ k)) ≤
        (balanceChoices (balanceScale q c p N)).card ∧
      ((balanceChoices (balanceScale q c p N)).card : ℝ) ≤
        (3 * log 4) ^ k * (N ^ k / ((∏ s, (p s : ℝ)) * (log N) ^ k)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((eventually_card_balancingPrimes.and
    (eventually_balancing_half_gt k)).and (eventually_ge_atTop (2 : ℝ)))
  have hlarge : ∀ᶠ N : ℝ in atTop, X ≤ N ^ (3 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop X
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℝ)] with N hNX hN₂
  intro T inst q c p hq hp hc hprod
  let Q := balanceScale q c p N
  have hN : 0 < N := by linarith
  have hlogN : 0 < log N := log_pos (by linarith)
  have hbounds i := balanceScale_power_bounds hN hq hp hc hprod i
  have htest (i : Fin k) := hX (Q i) (hNX.trans (hbounds i).1)
  have hQ (i : Fin k) : 0 < Q i := balanceScale_pos q c p N i
  have hlog (i : Fin k) : 0 < log (Q i) := log_pos (by have := (htest i).2; linarith)
  have hlo (i : Fin k) : (3 / 4 : ℝ) * log N ≤ log (Q i) := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN _) (hbounds i).1
  have hhi (i : Fin k) : log (Q i) ≤ log N := log_le_log (hQ i) (hbounds i).2
  have hprodQ := prod_balanceScale hN hq hp hc
  have hconst (C : ℝ) : (∏ i, C * Q i / log N) =
      C ^ k * (N ^ k / ((∏ s, (p s : ℝ)) * (log N) ^ k)) := by
    rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin]
    rw [show ∏ i, Q i = N ^ k / ∏ s, (p s : ℝ) from hprodQ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let b (i : Fin k) := log 2 / 8 * Q i / log (Q i)
  constructor
  · rw [← hconst (log 2 / 8)]
    refine (Finset.prod_le_prod₀ (g := b) (fun i _ => ?_) (fun i _ => ?_)).trans ?_
    · positivity [hQ i]
    · exact div_le_div_of_nonneg_left (by positivity [hQ i]) (hlog i) (hhi i)
    · apply prod_le_card_balanceChoices b (fun i => by positivity [hQ i, hlog i])
      intro i
      have hk := (htest i).1.2
      have h := (htest i).1.1.1
      change log 2 / 8 * Q i / log (Q i) + k ≤ (balancingPrimes (Q i)).card
      have hre : log 2 / 4 * Q i / log (Q i) = 2 * (log 2 / 8 * Q i / log (Q i)) := by ring
      rw [hre] at h
      linarith only [h, hk]
  · rw [← hconst (3 * log 4)]
    refine ((Nat.cast_le (α := ℝ)).mpr (card_balanceChoices_le Q)).trans ?_
    push_cast
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    refine (htest j).1.1.2.trans ?_
    apply (div_le_div_iff₀ (hlog j) hlogN).mpr
    have h := mul_le_mul_of_nonneg_left (hlo j) (show 0 ≤ log 4 * Q j by positivity [hQ j])
    have h₀ := mul_nonneg (show 0 ≤ log 4 * Q j by positivity [hQ j]) (hlogN.le)
    nlinarith only [h, h₀]

/-- The fixed-slot version of the uniform balancing-choice bound. -/
theorem balanceChoices_card_bounds (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {q : ℕ} {c : S → Fin k → ℕ} {p : S → ℕ},
      0 < q → (∀ s, 0 < p s) → (∀ s, ∑ i, c s i = q) →
      (∏ s, (p s : ℝ)) ≤ N ^ (1 / 4 : ℝ) →
      (log 2 / 8) ^ k * (N ^ k / ((∏ s, (p s : ℝ)) * (log N) ^ k)) ≤
        (balanceChoices (balanceScale q c p N)).card ∧
      ((balanceChoices (balanceScale q c p N)).card : ℝ) ≤
        (3 * log 4) ^ k * (N ^ k / ((∏ s, (p s : ℝ)) * (log N) ^ k)) :=
  (balanceChoices_card_bounds_uniform k).mono fun _ h => h (T := S)

end

end Problem34
