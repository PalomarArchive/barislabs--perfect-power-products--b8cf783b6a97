module

public import Problem34.PairFamilies
public import Problem34.SquarefreeBoxes
public import Problem34.DiagonalTransfer
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section

/-! A harmonic family of disjoint forbidden pairs for every degree `d ≥ 4`. -/

namespace Problem34

open Filter Finset
open scoped BigOperators Topology

noncomputable section

private def leftScale (d p : ℕ) : ℝ := (p : ℝ) ^ (-((d : ℝ) - 3) / ((d : ℝ) - 2))

private def rightScale (d p : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 2))

/-- The area multiplier is exactly the reciprocal prime. -/
private theorem scale_mul {d p : ℕ} (hd : 4 ≤ d) (hp : p.Prime) :
    leftScale d p * rightScale d p = 1 / (p : ℝ) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hd₀ : (4 : ℝ) ≤ d := by exact_mod_cast hd
  unfold leftScale rightScale
  rw [← Real.rpow_add hp₀, ← add_div, show -((d : ℝ) - 3) + -1 = -((d : ℝ) - 2) by ring,
    neg_div, div_self (by linarith : (d : ℝ) - 2 ≠ 0), Real.rpow_neg_one, one_div]

/-- The left scale cannot exceed the right, even at degree four. -/
private theorem leftScale_le_rightScale {d p : ℕ} (hd : 4 ≤ d) (hp : p.Prime) :
    leftScale d p ≤ rightScale d p := by
  have hd₀ : (4 : ℝ) ≤ d := by exact_mod_cast hd
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Both endpoints of a forbidden pair satisfy the same power cutoff. -/
private theorem scales_fit {d p : ℕ} (hd : 4 ≤ d) (hp : p.Prime) :
    leftScale d p * rightScale d p ^ (d - 1) * (p : ℝ) ^ 2 = 1 ∧
    rightScale d p * leftScale d p ^ (d - 1) * (p : ℝ) ^ (d - 2) = 1 := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hd₀ : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (d : ℝ) - 2 ≠ 0 := by linarith
  constructor <;> unfold leftScale rightScale <;>
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀.le, ← Real.rpow_add hp₀,
      ← Real.rpow_natCast, ← Real.rpow_add hp₀]
  · apply Eq.trans _ (Real.rpow_zero (p : ℝ))
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    field_simp
    ring
  · apply Eq.trans _ (Real.rpow_zero (p : ℝ))
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    field_simp
    ring

private def tagPair (p : ℕ) : (ℕ × ℕ) ↪ ℕ × ℕ × ℕ :=
  ⟨fun x => (x.1 + 1, x.2 + 1, p), by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp_all⟩

private def primeTriples (d p N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (primeAvoidingBox p (leftScale d p) (rightScale d p) N).map (tagPair p)

/-- Restoring positive indexing gives ordered squarefree triples in range. -/
private theorem primeTriples_spec {d p N : ℕ} (hd : 4 ≤ d) (hp : p.Prime)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ primeTriples d p N) :
    x.2.2 = p ∧ Squarefree (x.1 * x.2.1 * x.2.2) ∧ x.1 < x.2.1 ∧
      x.1 * x.2.1 ^ (d - 1) * x.2.2 ^ 2 ≤ N ^ d ∧
      x.2.1 * x.1 ^ (d - 1) * x.2.2 ^ (d - 2) ≤ N ^ d := by
  obtain ⟨⟨u, v⟩, hmem, rfl⟩ := mem_map.mp hx
  obtain ⟨hu, hv, hv₀, hsq, hpu, hpv⟩ := mem_primeAvoidingBox.mp hmem
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnonneg₁ : 0 ≤ leftScale d p := Real.rpow_nonneg hp₀.le _
  have hnonneg₂ : 0 ≤ rightScale d p := Real.rpow_nonneg hp₀.le _
  have hcomp : ⌊leftScale d p / 2 * N⌋₊ ≤ ⌊rightScale d p / 2 * N⌋₊ :=
    Nat.floor_mono (by gcongr; exact leftScale_le_rightScale hd hp)
  have huv : u + 1 < v + 1 := by omega
  have hcop : (p : ℕ).Coprime ((u + 1) * (v + 1)) := hp.coprime_iff_not_dvd.mpr
    (fun h => (hp.dvd_mul.mp h).elim hpu hpv)
  have hUr : (u + 1 : ℝ) ≤ leftScale d p * N := by
    have h := (Nat.le_floor_iff (by positivity : 0 ≤ leftScale d p / 2 * N)).mp hu
    push_cast at h
    exact h.trans (by gcongr; linarith)
  have hVr : (v + 1 : ℝ) ≤ rightScale d p * N := by
    exact_mod_cast (Nat.le_floor_iff (by positivity : 0 ≤ rightScale d p * N)).mp hv
  have hpow : (N : ℝ) * (N : ℝ) ^ (d - 1) = (N : ℝ) ^ d := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have fit {x y e : ℕ} {a b : ℝ}
      (hx : (x + 1 : ℝ) ≤ a * N) (hy : (y + 1 : ℝ) ≤ b * N)
      (hs : a * b ^ (d - 1) * (p : ℝ) ^ e = 1) :
      (x + 1) * (y + 1) ^ (d - 1) * p ^ e ≤ N ^ d := by
    have hreal := calc
      (x + 1 : ℝ) * (y + 1 : ℝ) ^ (d - 1) * (p : ℝ) ^ e ≤
          (a * N) * (b * N) ^ (d - 1) * (p : ℝ) ^ e := by
        gcongr
        exact le_trans (by positivity) hx
      _ = (a * b ^ (d - 1) * (p : ℝ) ^ e) * ((N : ℝ) * (N : ℝ) ^ (d - 1)) := by
        rw [mul_pow]
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = (N : ℝ) ^ d := by rw [hs, one_mul, hpow]
    exact_mod_cast hreal
  obtain ⟨h₁, h₂⟩ := scales_fit hd hp
  exact ⟨rfl, (Nat.squarefree_mul hcop.symm).mpr ⟨hsq, hp.squarefree⟩, huv,
    fit hUr hVr h₁, fit hVr hUr h₂⟩

/-- Every prime tail has finite subsums as large as desired. -/
private theorem arbitrarily_large_prime_sums (K : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ K ≤ p) ∧ C < ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let f (p : ℕ) : ℝ := Set.indicator {p | p.Prime} (fun p : ℕ => 1 / (p : ℝ)) p
  have hf (p : ℕ) : 0 ≤ f p := by
    simp only [f, Set.indicator]
    split_ifs <;> positivity
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp
    not_summable_one_div_on_primes
  obtain ⟨M, hKM, hM⟩ := ((eventually_ge_atTop K).and
    (tendsto_atTop.mp hlim (C + (∑ p ∈ range K, f p) + 1))).exists
  refine ⟨(Ico K M).filter Nat.Prime, fun p hp =>
    ⟨(mem_filter.mp hp).2, (mem_Ico.mp (mem_filter.mp hp).1).1⟩, ?_⟩
  change C + (∑ p ∈ range K, f p) + 1 ≤ ∑ p ∈ range M, f p at hM
  rw [← sum_range_add_sum_Ico f hKM] at hM
  have h : C < ∑ p ∈ Ico K M, f p := by linarith
  rw [sum_filter]
  simpa only [f, Set.indicator, Set.mem_ofPred_eq] using h

/-- For every degree `d ≥ 4`, the normalised distinct-pair deletion count diverges. -/
theorem tendsto_deletionCount_pair_large_distinct {d : ℕ} (hd : 4 ≤ d) :
    Tendsto (fun n : ℕ => (deletionCount .distinct 2 d n (by decide) : ℝ) / (n : ℝ) ^ (2 / (d : ℝ)))
      atTop atTop := by
  apply tendsto_normalised_atTop_of_powers (deletionCount_mono .distinct (by decide : 0 < 2))
    (by omega : d ≠ 0)
  refine tendsto_atTop.mpr fun C => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / squarefreePairDensity)
  have hδ : 0 < squarefreePairDensity / 16 := by positivity [squarefreePairDensity_pos]
  obtain ⟨S, hS, hsum⟩ := arbitrarily_large_prime_sums K (C / (squarefreePairDensity / 16))
  have hevent (p : ℕ) (hp : p ∈ S) : ∀ᶠ N : ℕ in atTop,
      squarefreePairDensity / 16 * (1 / (p : ℝ)) ≤
        ((primeTriples d p N).card : ℝ) / (N : ℝ) ^ 2 := by
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast (hS p hp).1.pos
    have hpK : (K : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
    simpa only [primeTriples, card_map, mul_assoc, scale_mul hd (hS p hp).1] using
      (eventually_card_primeAvoidingBox (a := leftScale d p) (b := rightScale d p)
        (hS p hp).1.pos (Real.rpow_pos_of_pos hp₀ _)
        (Real.rpow_pos_of_pos hp₀ _) (hK.trans_le hpK))
  filter_upwards [(eventually_all_finset S).mpr hevent] with N hN
  let T := S.biUnion fun p => primeTriples d p N
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun p => primeTriples d p N) := by
    intro p hp q hq hpq
    change Disjoint (primeTriples d p N) (primeTriples d q N)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hpq ((primeTriples_spec hd (hS p hp).1 hx).1.symm.trans
      (primeTriples_spec hd (hS q hq).1 hx').1)
  have hcount : T.card ≤ deletionCount .distinct 2 d (N ^ d) (by decide) := by
    apply card_le_deletionCount_pair_of_squarefree hd T
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    exact (primeTriples_spec hd (hS p hp).1 hxp).2
  calc
    C ≤ squarefreePairDensity / 16 * ∑ p ∈ S, 1 / (p : ℝ) := by
      exact ((div_lt_iff₀' hδ).mp hsum).le
    _ ≤ (T.card : ℝ) / (N : ℝ) ^ 2 := by
      rw [mul_sum, show T.card = _ from card_biUnion hdisj, Nat.cast_sum]
      simp_rw [div_eq_mul_inv, sum_mul] at hN ⊢
      exact sum_le_sum hN
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)

/-- For every degree `d ≥ 4`, the normalised pair deletion count diverges for both variants. -/
theorem tendsto_deletionCount_pair_large (kind : TupleKind) {d : ℕ} (hd : 4 ≤ d) :
    Tendsto (fun n : ℕ => (deletionCount kind 2 d n (by decide) : ℝ) / (n : ℝ) ^ (2 / (d : ℝ)))
      atTop atTop := by
  cases kind with
  | distinct => exact tendsto_deletionCount_pair_large_distinct hd
  | repeated =>
    apply tendsto_atTop_mono _ (tendsto_deletionCount_pair_large_distinct hd)
    intro n
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact_mod_cast (deletionCount_distinct_le_repeated (k := 2) (d := d) (n := n) (by decide))

end

end Problem34
