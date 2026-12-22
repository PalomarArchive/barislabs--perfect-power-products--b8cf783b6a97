module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Avoiding products of one fewer factor than the power

This refutes the proposed lower bound in Problem 34 of Fleiner, Juhász, Kövér, Pach
and Sándor for `k = d - 1` and `d ≥ 4`. We work on the subsequence `n = N^d`.

We take the exponent to be `m + 2` and the tuple length to be `m + 1`.
The square part of each factor supplies its share of the root. Outside the primes
of the resulting excess, every prime used by a tuple occurs in one square part
and in `m` squarefree parts.

We discard integers with square parts above `TN` or residual parts at most
`N^m/T^2`. Any surviving tuple is then in a fixed rectangle at scale
`N × N^m`. The finite second-moment bound controls the number of pairs where
either coordinate's prime count deviates by more than a quarter of its mean.
We can make this fraction arbitrarily small by choosing a finite set of large
primes with a sufficiently large reciprocal sum.
-/

open Finset
open scoped BigOperators

namespace PowerDiagonal

private def squarePart (a : ℕ) : ℕ := Nat.floorRoot 2 a

private def residualPart (a : ℕ) : ℕ := a / squarePart a ^ 2

/-- Every positive integer is a square times its squarefree residual part. -/
private theorem split_part (a : ℕ) (ha : a ≠ 0) :
    squarePart a ^ 2 * residualPart a = a ∧
      squarePart a ≠ 0 ∧ Squarefree (residualPart a) := by
  have hs : squarePart a ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, ha⟩
  have hd : squarePart a ^ 2 ∣ a := Nat.floorRoot_pow_dvd
  have h : squarePart a ^ 2 * residualPart a = a := Nat.mul_div_cancel' hd
  have hr : residualPart a ≠ 0 := by
    intro hz
    exact ha (by simpa [hz] using h.symm)
  refine ⟨h, hs, Nat.squarefree_of_factorization_le_one hr fun p => ?_⟩
  have hfac := congrArg (fun n : ℕ => n.factorization p) h
  rw [Nat.factorization_mul (pow_ne_zero _ hs) hr] at hfac
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have hs' : (squarePart a).factorization p = a.factorization p / 2 := by
    simp [squarePart, Finsupp.floorDiv_apply]
  omega

/-- The product of the square parts is divisible by the root. -/
private theorem root_dvd {m : ℕ}
    {a : Fin (m + 1) → ℕ} (ha : ∀ i, a i ≠ 0) {x : ℕ} (hx : x ≠ 0)
    (hpow : ∏ i, a i = x ^ (m + 2)) : x ∣ ∏ i, squarePart (a i) := by
  have hs : ∀ i, squarePart (a i) ≠ 0 := fun i => (split_part _ (ha i)).2.1
  rw [← Nat.factorization_le_iff_dvd hx (prod_ne_zero_iff.mpr fun i _ => hs i)]
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => hs i)]
  -- At most one copy of p per factor remains outside its square.
  have heach (i : Fin (m + 1)) :
      (a i).factorization p ≤ 2 * (squarePart (a i)).factorization p + 1 := by
    simp [squarePart, Finsupp.floorDiv_apply]
    omega
  have hh := sum_le_sum (s := univ) fun i _ => heach i
  rw [← Nat.factorization_prod_apply (fun i _ => ha i), hpow] at hh
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, sum_const, card_univ, Fintype.card_fin, mul_one] at hh
  by_contra! h
  have hv : 1 ≤ x.factorization p := by omega
  have hmv : m ≤ m * x.factorization p := by simpa using Nat.mul_le_mul_left m hv
  rw [add_mul] at hh
  omega

private def hit (p a : ℕ) : ℝ := if p ∣ a then 1 else 0

private def primeCount (P : Finset ℕ) (a : ℕ) : ℝ :=
  ∑ p ∈ P, hit p a

private noncomputable def primeMean (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, 1 / (p : ℝ)

/-- Each prime avoiding the excess occurs in `m` times as many residual parts. -/
private theorem position_identity {m : ℕ} (hm : 2 ≤ m)
    {s r : Fin (m + 1) → ℕ} (hs : ∀ i, s i ≠ 0) (hr : ∀ i, Squarefree (r i))
    {E : ℕ} {p : ℕ} (hp : p.Prime) (hpE : ¬ p ∣ E)
    (hex : E ^ (m + 2) * (∏ i, r i) = (∏ i, s i) ^ m) :
    (∑ i, hit p (r i)) = (m : ℝ) * ∑ i, hit p (s i) := by
  have hE : E ≠ 0 := fun h => hpE (h ▸ dvd_zero p)
  let t := ∑ i, (s i).factorization p
  let o := ∑ i, (r i).factorization p
  have ho : o ≤ m + 1 := by
    calc
      o ≤ ∑ _i : Fin (m + 1), 1 := sum_le_sum fun i _ => (hr i).natFactorization_le_one p
      _ = m + 1 := by simp
  have h := congrArg (fun n : ℕ => n.factorization p) hex
  rw [Nat.factorization_mul (pow_ne_zero _ hE)
    (prod_ne_zero_iff.mpr fun i _ => (hr i).ne_zero)] at h
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpE, mul_zero, zero_add] at h
  rw [Nat.factorization_prod_apply (fun i _ => (hr i).ne_zero),
    Nat.factorization_prod_apply (fun i _ => hs i)] at h
  change o = m * t at h
  -- Two copies on the square side would require at least 2m residual positions.
  have ht : t ≤ 1 := by
    by_contra! hh
    have hmt := Nat.mul_le_mul_left m (show 2 ≤ t by omega)
    omega
  have indicator_eq_factorization {a : ℕ} (ha : a ≠ 0) (hf : a.factorization p ≤ 1) :
      (if p ∣ a then (1 : ℝ) else 0) = a.factorization p := by
    split_ifs with hpa
    · have hpos := hp.factorization_pos_of_dvd ha hpa
      rw [show a.factorization p = 1 by omega, Nat.cast_one]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa, Nat.cast_zero]
  have hs' (i : Fin (m + 1)) : (s i).factorization p ≤ 1 :=
    (single_le_sum (f := fun i => (s i).factorization p) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans ht
  simp_rw [hit, indicator_eq_factorization (hs _) (hs' _),
    indicator_eq_factorization (hr _).ne_zero ((hr _).natFactorization_le_one p)]
  exact_mod_cast h

/-- A set of large primes cannot give typical counts on both sides of a tuple. -/
private theorem incompatible_counts {m : ℕ} (hm : 2 ≤ m)
    {s r : Fin (m + 1) → ℕ} (hs : ∀ i, s i ≠ 0) (hr : ∀ i, Squarefree (r i))
    {E : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ E)
    (hex : E ^ (m + 2) * (∏ i, r i) = (∏ i, s i) ^ m)
    (hμ : 0 < primeMean P)
    (hL : ∀ i, 3 * primeMean P / 4 ≤ primeCount P (s i))
    (hU : ∀ i, primeCount P (r i) ≤ 5 * primeMean P / 4) : False := by
  have hsum : ∑ i, primeCount P (r i) = (m : ℝ) * ∑ i, primeCount P (s i) := by
    unfold primeCount
    rw [sum_comm]
    conv_rhs => rw [sum_comm, mul_sum]
    exact sum_congr rfl fun p hp => position_identity hm hs hr (hP p hp).1 (hP p hp).2 hex
  have hlow := sum_le_sum (s := (univ : Finset (Fin (m + 1)))) fun i _ => hL i
  have hupp := sum_le_sum (s := (univ : Finset (Fin (m + 1)))) fun i _ => hU i
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < ((m : ℝ) + 1) * primeMean P := by positivity
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    at hlow hupp
  have hcomp := mul_le_mul_of_nonneg_right hm' (le_trans (by positivity) hlow)
  rw [hsum] at hupp
  linarith only [hlow, hupp, hcomp, hpos]

private def residualBound (m T : ℕ) : ℕ := (T ^ 2) ^ m * (T ^ (m + 1)) ^ m

/-- In the retained coordinate ranges the excess and every residual part are bounded. -/
private theorem rectangle {m T N : ℕ} (hN : 0 < N)
    {a : Fin (m + 1) → ℕ} (ha : ∀ i, a i ≠ 0) {x : ℕ}
    (hpow : ∏ i, a i = x ^ (m + 2))
    (hS : ∀ i, squarePart (a i) ≤ T * N)
    (hR : ∀ i, N ^ m ≤ T ^ 2 * residualPart (a i)) :
    ∃ E : ℕ, 0 < E ∧ E ≤ T ^ (m + 1) ∧
      E ^ (m + 2) * (∏ i, residualPart (a i)) = (∏ i, squarePart (a i)) ^ m ∧
      ∀ i, residualPart (a i) ≤ residualBound m T * N ^ m := by
  let s := squarePart ∘ a
  let r := residualPart ∘ a
  let S := ∏ i, s i
  let R := ∏ i, r i
  have haP : (∏ i, a i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => ha i
  have hx : x ≠ 0 := by
    rintro rfl
    exact haP (by simpa using hpow)
  obtain ⟨E, hE⟩ : x ∣ S := root_dvd ha hx hpow
  have hS0 : S ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (split_part _ (ha i)).2.1
  have hEpos : 0 < E := Nat.pos_of_ne_zero fun h => hS0 (by simp [hE, h])
  have hA : S ^ 2 * R = x ^ (m + 2) := by
    rw [← hpow]
    dsimp [S, R]
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (split_part _ (ha i)).1
  have hex : E ^ (m + 2) * R = S ^ m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    calc
      (E ^ (m + 2) * R) * x ^ 2 = E ^ m * ((x * E) ^ 2 * R) := by
        rw [pow_add E, mul_pow]
        ring
      _ = S ^ m * x ^ 2 := by rw [← hE, hA, pow_add, hE, mul_pow]; ring
  have hS' : S ≤ (T * N) ^ (m + 1) := by
    exact (prod_le_prod' (fun i _ => hS i)).trans_eq (by simp)
  have hs_pow : S ^ m ≤ (T ^ (m + 1)) ^ m * (N ^ m) ^ (m + 1) := by
    have h := Nat.pow_le_pow_left hS' m
    rw [mul_pow, mul_pow, ← pow_mul N, mul_comm (m + 1) m, pow_mul N] at h
    exact h
  have prod_lower (I : Finset (Fin (m + 1))) :
      (N ^ m) ^ I.card ≤ (T ^ 2) ^ I.card * ∏ i ∈ I, r i := by
    have h : ∏ i ∈ I, N ^ m ≤ ∏ i ∈ I, T ^ 2 * r i :=
      prod_le_prod' fun i _ => hR i
    simpa [prod_mul_distrib] using h
  refine ⟨E, hEpos, ?_, hex, fun i => ?_⟩
  · have hlo : (N ^ m) ^ (m + 1) ≤ (T ^ 2) ^ (m + 1) * R := by
      simpa [R] using prod_lower univ
    apply (Nat.pow_le_pow_iff_left (by omega : m + 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right (c := (N ^ m) ^ (m + 1)) _ (by positivity)
    calc
      E ^ (m + 2) * (N ^ m) ^ (m + 1) ≤ E ^ (m + 2) * ((T ^ 2) ^ (m + 1) * R) :=
        Nat.mul_le_mul_left _ hlo
      _ = (T ^ 2) ^ (m + 1) * S ^ m := by rw [← hex]; ring
      _ ≤ (T ^ 2) ^ (m + 1) * ((T ^ (m + 1)) ^ m * (N ^ m) ^ (m + 1)) :=
        Nat.mul_le_mul_left _ hs_pow
      _ = (T ^ (m + 1)) ^ (m + 2) * (N ^ m) ^ (m + 1) := by
        rw [pow_add (T ^ (m + 1)), ← pow_mul T 2, ← pow_mul T (m + 1) 2,
          mul_comm 2 (m + 1)]
        ring
  · have hlo : (N ^ m) ^ m ≤ (T ^ 2) ^ m * ∏ j ∈ univ.erase i, r j := by
      simpa using prod_lower (univ.erase i)
    have hR' : R ≤ (T ^ (m + 1)) ^ m * (N ^ m) ^ (m + 1) := by
      rw [← hex] at hs_pow
      exact (le_mul_of_one_le_left' (Nat.one_le_pow _ _ hEpos)).trans hs_pow
    change r i ≤ residualBound m T * N ^ m
    apply Nat.le_of_mul_le_mul_right (c := (N ^ m) ^ m) _ (by positivity)
    calc
      r i * (N ^ m) ^ m ≤ r i * ((T ^ 2) ^ m * ∏ j ∈ univ.erase i, r j) :=
        Nat.mul_le_mul_left _ hlo
      _ = (T ^ 2) ^ m * R := by
        rw [mul_left_comm, mul_prod_erase _ _ (mem_univ i)]
      _ ≤ (T ^ 2) ^ m * ((T ^ (m + 1)) ^ m * (N ^ m) ^ (m + 1)) :=
        Nat.mul_le_mul_left _ hR'
      _ = residualBound m T * N ^ m * (N ^ m) ^ m := by
        rw [residualBound, pow_succ (N ^ m)]
        ring

/-- Arbitrarily large reciprocal mass is available beyond any fixed cutoff. -/
private theorem primes_with_large_mean (C : ℕ) (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ C < p) ∧ B < primeMean P := by
  let f (p : ℕ) := if p.Prime ∧ C < p then (1 : ℝ) / p else 0
  by_contra! h
  have hf : Summable f := by
    refine summable_of_sum_le (c := B) (fun p => ?_) (fun I => ?_)
    · unfold f
      split <;> positivity
    · let P := I.filter fun p => p.Prime ∧ C < p
      simpa only [P, primeMean, sum_filter, f] using h P (fun p hp => (mem_filter.mp hp).2)
  apply not_summable_one_div_on_primes
  apply hf.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_gt_atTop C] with p hp
  simp [f, hp, Set.indicator_apply]

/-- Count positive multiples up to the endpoint, including the endpoint itself. -/
private theorem card_multiples_Icc (p Y : ℕ) :
    ((Icc 1 Y).filter fun a => p ∣ a).card = Y / p := by
  have hI : Icc 1 Y = (range (Y + 1)).filter (· ≠ 0) := by
    ext a
    simp
    omega
  rw [hI, filter_filter]
  simpa only [and_comm] using Nat.card_multiples' Y p

/-- The sum of divisibility indicators counts the same multiples over the reals. -/
private theorem sum_hit (p Y : ℕ) :
    ∑ a ∈ Icc 1 Y, hit p a = ((Y / p : ℕ) : ℝ) := by
  simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_multiples_Icc]

/-- The sum of squared deviations uses the exact count of multiples in an interval. -/
private theorem variance_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (Y : ℕ) :
    ∑ a ∈ Icc 1 Y, (primeCount P a - primeMean P) ^ 2 ≤
      primeMean P * Y + 2 * primeMean P * P.card := by
  let μ := primeMean P
  let I := Icc 1 Y
  have hw (a : ℕ) : primeCount P a = ∑ p ∈ P, hit p a := rfl
  have hμ : 0 ≤ μ := sum_nonneg fun _ _ => by positivity
  have hcard : I.card = Y := by simp [I]
  have hmean : (Y : ℝ) * μ - P.card ≤ ∑ a ∈ I, primeCount P a := by
    simp_rw [hw]
    rw [sum_comm]
    calc
      (Y : ℝ) * μ - P.card = ∑ p ∈ P, ((Y : ℝ) / p - 1) := by
        simp only [μ, primeMean, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum,
          div_eq_mul_inv, one_mul]
      _ ≤ ∑ p ∈ P, ∑ a ∈ I, hit p a :=
        sum_le_sum fun p _ => by
          rw [sum_hit]
          simpa only [Nat.floor_div_eq_div] using (Nat.sub_one_lt_floor ((Y : ℝ) / p)).le
  have hjoint (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      ∑ a ∈ I, hit p a * hit q a ≤ (Y : ℝ) * (1 / p * (1 / q)) +
        if q = p then (Y : ℝ) / p else 0 := by
    by_cases h : q = p
    · subst q
      have hself (a : ℕ) : hit p a * hit p a = hit p a := by
        simp only [hit]; split <;> norm_num
      simp_rw [hself]
      exact ((sum_hit p Y).le.trans Nat.cast_div_le).trans
        (le_add_of_nonneg_left (by positivity))
    · simp only [h, if_false, add_zero]
      have hprod (a : ℕ) : hit p a * hit q a = hit (p * q) a := by
        have hiff : p * q ∣ a ↔ p ∣ a ∧ q ∣ a :=
          ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
            fun hq' => Nat.Prime.dvd_mul_of_dvd_ne (Ne.symm h) (hP p hp) (hP q hq)
              hq'.1 hq'.2⟩
        by_cases hpa : p ∣ a <;> by_cases hqa : q ∣ a <;> simp [hit, hiff, hpa, hqa]
      simp_rw [hprod]
      rw [sum_hit]
      exact Nat.cast_div_le.trans_eq (by simp [div_eq_mul_inv, mul_comm])
  have hsecond : ∑ a ∈ I, primeCount P a ^ 2 ≤ (Y : ℝ) * (μ ^ 2 + μ) := by
    calc
      ∑ a ∈ I, primeCount P a ^ 2 = ∑ p ∈ P, ∑ q ∈ P, ∑ a ∈ I, hit p a * hit q a := by
        simp_rw [hw, pow_two, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ p ∈ P, ∑ q ∈ P,
          ((Y : ℝ) * (1 / p * (1 / q)) + if q = p then (Y : ℝ) / p else 0) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => hjoint p q hp hq
      _ = (Y : ℝ) * (μ ^ 2 + μ) := by
        simp only [sum_add_distrib, mul_add]
        congr 1
        · simp_rw [← mul_sum, ← sum_mul]
          simp only [μ, primeMean, pow_two]
        · calc
            ∑ p ∈ P, ∑ q ∈ P, (if q = p then (Y : ℝ) / p else 0) =
                ∑ p ∈ P, (Y : ℝ) / p := sum_congr rfl fun p hp => by simp [hp]
            _ = (Y : ℝ) * μ := by
              simp only [μ, primeMean, mul_sum, div_eq_mul_inv, one_mul]
  have hexpand :
      ∑ a ∈ I, (primeCount P a - μ) ^ 2 =
        (∑ a ∈ I, primeCount P a ^ 2) -
        2 * μ * (∑ a ∈ I, primeCount P a) + (Y : ℝ) * μ ^ 2 := by
    simp_rw [show ∀ z : ℝ, (z - μ) ^ 2 = z ^ 2 - 2 * μ * z + μ ^ 2 by
      intro z; ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]
  have hmul := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * μ by positivity)
  change ∑ a ∈ I, (primeCount P a - μ) ^ 2 ≤ μ * Y + 2 * μ * P.card
  rw [hexpand]
  linarith only [hsecond, hmul]

private noncomputable def atypical (P : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter fun a => primeMean P / 4 < |primeCount P a - primeMean P|

/-- At most `32Y/μ` integers in `[1,Y]` differ from the prime mean by over a quarter. -/
private theorem atypical_card {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hμ : 0 < primeMean P) {Y : ℕ} (hY : 2 * P.card ≤ Y) :
    ((atypical P Y).card : ℝ) ≤ 32 * Y / primeMean P := by
  let μ := primeMean P
  have hmarkov : ((atypical P Y).card : ℝ) * (μ / 4) ^ 2 ≤
      ∑ a ∈ Icc 1 Y, (primeCount P a - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum (g := fun a => (primeCount P a - μ) ^ 2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
    intro a ha
    have h := (mem_filter.mp ha).2
    rw [← sq_abs (primeCount P a - μ)]
    exact pow_le_pow_left₀ (by positivity) h.le 2
  have hY' : (2 : ℝ) * P.card ≤ Y := by exact_mod_cast hY
  have hlarge := mul_le_mul_of_nonneg_left hY' hμ.le
  have hbound := variance_bound hP Y
  apply (le_div_iff₀ hμ).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < μ / 16 by positivity)).mp
  change ((atypical P Y).card : ℝ) * μ * (μ / 16) ≤ 32 * Y * (μ / 16)
  change ∑ a ∈ Icc 1 Y, (primeCount P a - μ) ^ 2 ≤ μ * Y + 2 * μ * P.card at hbound
  linarith only [hmarkov, hlarge, hbound]

private def pairProducts (S R : Finset ℕ) : Finset ℕ :=
  (S ×ˢ R).image fun t => t.1 ^ 2 * t.2

/-- Counting pairs bounds the number of different products. -/
private theorem pairProducts_card (S R : Finset ℕ) :
    ((pairProducts S R).card : ℝ) ≤ (S.card : ℝ) * R.card := by
  have h : (pairProducts S R).card ≤ S.card * R.card :=
    card_image_le.trans_eq (card_product S R)
  exact_mod_cast h

private def largeSquare (n L : ℕ) : Finset ℕ :=
  (Ico L n).biUnion fun j => (Icc 1 n).filter fun a => (j + 1) ^ 2 ∣ a

/-- Counting residual parts for each large square gives a telescoping reciprocal tail. -/
private theorem largeSquare_card {n L : ℕ} (hL : 0 < L) :
    ((largeSquare n L).card : ℝ) ≤ (n : ℝ) / L := by
  by_cases hLn : L ≤ n
  · have hcard : (largeSquare n L).card ≤ ∑ j ∈ Ico L n, n / (j + 1) ^ 2 :=
      card_biUnion_le.trans_eq <| sum_congr rfl fun j _ => card_multiples_Icc _ _
    calc
      ((largeSquare n L).card : ℝ) ≤ ∑ j ∈ Ico L n, ((n / (j + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      _ ≤ ∑ j ∈ Ico L n, (n : ℝ) * (1 / j - 1 / ((j : ℝ) + 1)) := by
        apply sum_le_sum
        intro j hj
        have hj' : (0 : ℝ) < j := by exact_mod_cast hL.trans_le (mem_Ico.mp hj).1
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hu : (1 : ℝ) / (j + 1) ^ 2 ≤ 1 / j - 1 / ((j : ℝ) + 1) := by
          rw [div_sub_div _ _ hj'.ne' hj1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        refine Nat.cast_div_le.trans ?_
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
      _ = (n : ℝ) * (1 / L - 1 / n) := by
        rw [← mul_sum]
        congr 1
        simpa only [← sum_neg_distrib, neg_sub, Nat.cast_add, Nat.cast_one] using
          congrArg Neg.neg (sum_Ico_sub (fun j : ℕ => (1 : ℝ) / j) hLn)
      _ ≤ (n : ℝ) * (1 / L) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg n)
      _ = (n : ℝ) / L := by simp [div_eq_mul_inv]
  · simp [largeSquare, Ico_eq_empty_of_le (le_of_not_ge hLn), div_nonneg]

/-- Every integer in the interval with a square part above the cutoff is counted. -/
private theorem mem_largeSquare {a n L : ℕ} (ha : a ∈ Icc 1 n) (hL : L < squarePart a) :
    a ∈ largeSquare n L := by
  obtain ⟨ha', han⟩ := mem_Icc.mp ha
  have hd : squarePart a ^ 2 ∣ a := Nat.floorRoot_pow_dvd
  have hs : squarePart a ≤ a :=
    Nat.le_of_dvd ha' ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show squarePart a ≠ 0 by omega)
  change squarePart a = j + 1 at hj
  exact mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨by omega, by omega⟩,
    mem_filter.mpr ⟨ha, by rwa [← hj]⟩⟩

/-- On the complement of the exceptional set both one-sided bounds hold. -/
private theorem typical_bounds {P : Finset ℕ} {Y a : ℕ} (ha : a ∈ Icc 1 Y)
    (h : a ∉ atypical P Y) :
    3 * primeMean P / 4 ≤ primeCount P a ∧ primeCount P a ≤ 5 * primeMean P / 4 := by
  have hnot : ¬ primeMean P / 4 < |primeCount P a - primeMean P| :=
    fun ht => h (mem_filter.mpr ⟨ha, ht⟩)
  obtain ⟨hl, hu⟩ := abs_le.mp (le_of_not_gt hnot)
  constructor <;> linarith

/-- Budget a quarter each for two size cutoffs and two prime-count exceptions. -/
private theorem sparse_deletions {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ D : Finset ℕ,
      D ⊆ Icc 1 (N ^ (m + 2)) ∧ (D.card : ℝ) ≤ ε * (N : ℝ) ^ (m + 1) ∧
      ∀ a : Fin (m + 1) → ℕ, (∀ i, a i ∈ Icc 1 (N ^ (m + 2)) \ D) →
        ∀ x : ℕ, ∏ i, a i ≠ x ^ (m + 2) := by
  obtain ⟨T, hT⟩ := exists_nat_gt (4 / ε)
  have hT' : (0 : ℝ) < T := lt_trans (by positivity) hT
  have hTpos : 0 < T := by exact_mod_cast hT'
  have hbudgetT : (1 : ℝ) / T ≤ ε / 4 := by
    apply (div_le_iff₀ hT').mpr
    linarith only [(div_lt_iff₀ hε).mp hT]
  let B := residualBound m T
  have hB : 0 < B := by dsimp [B, residualBound]; positivity
  let C := (T : ℝ) * B
  obtain ⟨P, hP, hPμ⟩ := primes_with_large_mean (T ^ (m + 1)) (128 * C / ε)
  have hμ : 0 < primeMean P := lt_trans (by positivity) hPμ
  have hbudgetP : 32 * C / primeMean P ≤ ε / 4 := by
    apply (div_le_iff₀ hμ).mpr
    linarith only [(div_lt_iff₀ hε).mp hPμ]
  refine ⟨2 * P.card + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
  let n := N ^ (m + 2)
  let S := T * N
  let R := B * N ^ m
  let I := Icc 1 n
  let A := largeSquare n S
  let L := pairProducts (Icc 1 S) (Icc 1 (N ^ m / T ^ 2))
  let U := pairProducts (atypical P S) (Icc 1 R)
  let V := pairProducts (Icc 1 S) (atypical P R)
  let D := (A ∪ L ∪ U ∪ V) ∩ I
  have hSpos : 0 < S := Nat.mul_pos hTpos hNpos
  have hNS : N ≤ S := Nat.le_mul_of_pos_left _ hTpos
  have hNR : N ≤ R := by
    calc
      N = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ m := Nat.pow_le_pow_right hNpos (by omega)
      _ ≤ R := Nat.le_mul_of_pos_left _ hB
  refine ⟨D, inter_subset_right, ?_, ?_⟩
  · have hsmall : (L.card : ℝ) ≤ (N : ℝ) ^ (m + 1) / T := by
      calc
        (L.card : ℝ) ≤ (S : ℝ) * ((N ^ m / T ^ 2 : ℕ) : ℝ) := by
          simpa using pairProducts_card (Icc 1 S) (Icc 1 (N ^ m / T ^ 2))
        _ ≤ (S : ℝ) * ((N : ℝ) ^ m / (T : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_div_le.trans_eq (by push_cast; rfl)) (Nat.cast_nonneg S)
        _ = (N : ℝ) ^ (m + 1) / T := by
          simp only [S, Nat.cast_mul, pow_succ]
          field_simp [hT'.ne']
    have htail : (A.card : ℝ) ≤ (N : ℝ) ^ (m + 1) / T := by
      refine (largeSquare_card hSpos).trans_eq ?_
      simp only [n, S, Nat.cast_pow, Nat.cast_mul]
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      field_simp [hT'.ne', hN'.ne']
    have htyp {Y : ℕ} (hY : N ≤ Y) : ((atypical P Y).card : ℝ) ≤ 32 * Y / primeMean P :=
      atypical_card (fun p hp => (hP p hp).1) hμ (by omega)
    have hUcard : (U.card : ℝ) ≤ 32 * C / primeMean P * (N : ℝ) ^ (m + 1) := by
      have hu : (U.card : ℝ) ≤ ((atypical P S).card : ℝ) * R := by
        simpa using pairProducts_card (atypical P S) (Icc 1 R)
      refine hu.trans ((mul_le_mul_of_nonneg_right (htyp hNS) (Nat.cast_nonneg R)).trans_eq ?_)
      simp only [C, S, R, Nat.cast_mul, Nat.cast_pow, pow_succ]
      ring
    have hVcard : (V.card : ℝ) ≤ 32 * C / primeMean P * (N : ℝ) ^ (m + 1) := by
      have hv : (V.card : ℝ) ≤ (S : ℝ) * (atypical P R).card := by
        simpa using pairProducts_card (Icc 1 S) (atypical P R)
      refine hv.trans ((mul_le_mul_of_nonneg_left (htyp hNR) (Nat.cast_nonneg S)).trans_eq ?_)
      simp only [C, S, R, Nat.cast_mul, Nat.cast_pow, pow_succ]
      ring
    have hDcard : (D.card : ℝ) ≤ (A.card : ℝ) + L.card + U.card + V.card := by
      norm_cast
      have hAL := card_union_le A L
      have hU := card_union_le (A ∪ L) U
      have hV := card_union_le (A ∪ L ∪ U) V
      have hI : D.card ≤ (A ∪ L ∪ U ∪ V).card := card_le_card inter_subset_left
      omega
    have ht := mul_le_mul_of_nonneg_right hbudgetT (pow_nonneg hN'.le (m + 1))
    have hp := mul_le_mul_of_nonneg_right hbudgetP (pow_nonneg hN'.le (m + 1))
    simp only [div_eq_mul_inv, one_mul] at htail hsmall ht
    linarith only [hDcard, hUcard, hVcard, htail, hsmall, ht, hp]
  · intro a ha x hx
    have haI (i : Fin (m + 1)) : a i ∈ I := (mem_sdiff.mp (ha i)).1
    have hapos (i : Fin (m + 1)) : a i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (haI i)).1
    have hnot (i : Fin (m + 1)) : a i ∉ A ∪ L ∪ U ∪ V :=
      fun hi => (mem_sdiff.mp (ha i)).2 (mem_inter.mpr ⟨hi, haI i⟩)
    simp only [mem_union, not_or] at hnot
    have hsplit (i : Fin (m + 1)) := split_part (a i) (hapos i)
    have hpair (i : Fin (m + 1)) {X Y : Finset ℕ}
        (hs : squarePart (a i) ∈ X) (hr : residualPart (a i) ∈ Y) : a i ∈ pairProducts X Y := by
      exact mem_image.mpr ⟨(_, _), mem_product.mpr ⟨hs, hr⟩, (hsplit i).1⟩
    have hs (i : Fin (m + 1)) : squarePart (a i) ≤ S := by
      by_contra! h
      exact (hnot i).1.1.1 (mem_largeSquare (haI i) h)
    have hsI (i : Fin (m + 1)) : squarePart (a i) ∈ Icc 1 S :=
      mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hsplit i).2.1, hs i⟩
    have hr (i : Fin (m + 1)) : N ^ m ≤ T ^ 2 * residualPart (a i) := by
      by_contra! h
      have hr' : residualPart (a i) ∈ Icc 1 (N ^ m / T ^ 2) := by
        refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hsplit i).2.2.ne_zero, ?_⟩
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using h.le)
      exact (hnot i).1.1.2 (hpair i (hsI i) hr')
    obtain ⟨E, hEpos, hE, hidentity, hrupper⟩ := rectangle hNpos hapos hx hs hr
    have hri (i : Fin (m + 1)) : residualPart (a i) ∈ Icc 1 R :=
      mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hsplit i).2.2.ne_zero, hrupper i⟩
    refine incompatible_counts hm (fun i => (hsplit i).2.1) (fun i => (hsplit i).2.2)
      (P := P) (fun p hp => ⟨(hP p hp).1, ?_⟩) hidentity hμ ?_ ?_
    · intro hd
      exact (not_le_of_gt (hP p hp).2) ((Nat.le_of_dvd hEpos hd).trans hE)
    · refine fun i => (typical_bounds (hsI i) fun h => ?_).1
      exact (hnot i).1.2 (hpair i h (hri i))
    · refine fun i => (typical_bounds (hri i) fun h => ?_).2
      exact (hnot i).2 (hpair i (hsI i) h)

/-- For every `d ≥ 4`, `o(N^(d-1))` deletions in `[1,N^d]` suffice to avoid all products
of `d-1` factors that are `d`th powers. The factors may repeat. -/
theorem diagonal_sparse_deletions {d : ℕ} (hd : 4 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ D : Finset ℕ,
      D ⊆ Icc 1 (N ^ d) ∧ (D.card : ℝ) ≤ ε * (N : ℝ) ^ (d - 1) ∧
      ∀ a : Fin (d - 1) → ℕ, (∀ i, a i ∈ Icc 1 (N ^ d) \ D) →
        ∀ x : ℕ, ∏ i, a i ≠ x ^ d := by
  let m := d - 2
  have hd' : d = m + 2 := by omega
  have hm : 2 ≤ m := by omega
  rw [hd', show m + 2 - 1 = m + 1 by omega]
  exact sparse_deletions hm hε


end PowerDiagonal
