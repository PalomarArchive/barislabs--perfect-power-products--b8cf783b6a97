module

public import Problem34.PeriodicBoxes
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Truncating the prime-square tests for squarefree products has a uniform rectangle error. -/

namespace Problem34

open scoped BigOperators Topology
open Finset Filter

noncomputable section

/-- The squarefree-product condition truncated to primes at most `R`. -/
def noSmallSquare (R x y : ℕ) : Prop :=
  ∀ p ≤ R, p.Prime → ¬ p * p ∣ x * y

/-- A period for the squarefree-product condition truncated at `R`. -/
def squarefreePeriod (R : ℕ) : ℕ := 2 * R.factorial ^ 2

/-- The period is positive even when no prime is tested. -/
private theorem squarefreePeriod_pos (R : ℕ) : 0 < squarefreePeriod R := by
  unfold squarefreePeriod
  exact Nat.mul_pos (by decide) (pow_pos (Nat.factorial_pos _) _)

/-- The period is a multiple of each tested square. -/
private theorem prime_sq_dvd_squarefreePeriod {R p : ℕ} (hp : p.Prime) (hR : p ≤ R) :
    p * p ∣ squarefreePeriod R := by
  have h := Nat.dvd_factorial hp.pos hR
  exact dvd_mul_of_dvd_right (by simpa only [pow_two] using Nat.mul_dvd_mul h h) _

/-- The truncated test is periodic in the first variable. -/
private theorem noSmallSquare_add_left (R x y : ℕ) :
    noSmallSquare R (x + squarefreePeriod R) y ↔ noSmallSquare R x y := by
  unfold noSmallSquare
  simp only [add_mul]
  exact forall_congr' fun p => forall_congr' fun hR => forall_congr' fun hp =>
    not_congr (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (prime_sq_dvd_squarefreePeriod hp hR) _)).symm

/-- The truncated test is periodic in the second variable. -/
private theorem noSmallSquare_add_right (R x y : ℕ) :
    noSmallSquare R x (y + squarefreePeriod R) ↔ noSmallSquare R x y := by
  simpa only [noSmallSquare, mul_comm x] using noSmallSquare_add_left R y x

/-- A prime square either divides one factor or splits across both. -/
private theorem prime_sq_dvd_mul_cases {p x y : ℕ} (hp : p.Prime) (h : p * p ∣ x * y) :
    p * p ∣ x ∨ p * p ∣ y ∨ p ∣ x ∧ p ∣ y := by
  have h₁ := hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) h)
  rcases h₁ with hx | hy
  · obtain ⟨x', rfl⟩ := hx
    rw [mul_assoc] at h
    have h₂ := hp.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)
    rcases h₂ with hx' | hy'
    · exact Or.inl (Nat.mul_dvd_mul_left _ hx')
    · exact Or.inr (Or.inr ⟨dvd_mul_right _ _, hy'⟩)
  · obtain ⟨y', rfl⟩ := hy
    rw [mul_left_comm] at h
    have h₂ := hp.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)
    rcases h₂ with hx' | hy'
    · exact Or.inr (Or.inr ⟨hx', dvd_mul_right _ _⟩)
    · exact Or.inr (Or.inl (Nat.mul_dvd_mul_left _ hy'))

/-- Use the standard multiple count with either decision procedure. -/
private theorem card_filter_range_succ_dvd (m a : ℕ)
    [DecidablePred fun x : ℕ => a ∣ x + 1] :
    ((range m).filter fun x => a ∣ x + 1).card = m / a := by
  rw [← Nat.card_multiples m a]
  congr 1
  ext x
  simp only [mem_filter]

/-- Separate tests on each coordinate give a Cartesian product. -/
private theorem prefixPairs_sep (P Q : ℕ → Prop) (m n : ℕ) :
    prefixPairs (fun u v => P u ∧ Q v) m n =
      (by classical exact
        ((range m).filter fun x => P (x + 1)) ×ˢ ((range n).filter fun y => Q (y + 1))) := by
  classical
  ext ⟨u, v⟩
  simp only [mem_prefixPairs, mem_product, mem_filter, mem_range]
  tauto

/-- Count the three possible placements of the two prime factors. -/
private theorem card_bad_prime_rect {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    ((prefixPairs (fun u v => p * p ∣ u * v) m n).card : ℝ) ≤
      3 * (m : ℝ) * n / (p : ℝ) ^ 2 := by
  classical
  let A := prefixPairs (fun u _ => p * p ∣ u) m n
  let B := prefixPairs (fun _ v => p * p ∣ v) m n
  let C := prefixPairs (fun u v => p ∣ u ∧ p ∣ v) m n
  have hsub : prefixPairs (fun u v => p * p ∣ u * v) m n ⊆ A ∪ B ∪ C := by
    rintro ⟨u, v⟩ h
    obtain ⟨hu, hv, hp'⟩ := mem_prefixPairs.mp h
    rcases prime_sq_dvd_mul_cases hp hp' with hA | hB | hC
    · exact mem_union_left _ (mem_union_left _ (mem_prefixPairs.mpr ⟨hu, hv, hA⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_prefixPairs.mpr ⟨hu, hv, hB⟩))
    · exact mem_union_right _ (mem_prefixPairs.mpr ⟨hu, hv, hC⟩)
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) C.card))
  have hA : A.card = m / (p * p) * n := by
    have h := congrArg Finset.card (prefixPairs_sep (fun u => p * p ∣ u) (fun _ => True) m n)
    simpa [A, @card_filter_range_succ_dvd m (p * p) (Classical.decPred _)] using h
  have hB : B.card = m * (n / (p * p)) := by
    have h := congrArg Finset.card (prefixPairs_sep (fun _ => True) (fun v => p * p ∣ v) m n)
    simpa [B, @card_filter_range_succ_dvd n (p * p) (Classical.decPred _)] using h
  have hC : C.card = m / p * (n / p) := by
    have h := congrArg Finset.card (prefixPairs_sep (fun u => p ∣ u) (fun v => p ∣ v) m n)
    simpa [C, @card_filter_range_succ_dvd m p (Classical.decPred _),
      @card_filter_range_succ_dvd n p (Classical.decPred _)] using h
  rw [hA, hB, hC] at hc
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiv (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b :=
    (le_div_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  calc
    _ ≤ ((m / (p * p) : ℕ) : ℝ) * n + m * ((n / (p * p) : ℕ) : ℝ) +
        ((m / p : ℕ) : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ((m : ℝ) / (p * p : ℕ)) * n + m * ((n : ℝ) / (p * p : ℕ)) +
        ((m : ℝ) / p) * ((n : ℝ) / p) := by
      gcongr <;> first | exact hdiv _ _ hp.pos | exact hdiv _ _ (Nat.mul_pos hp.pos hp.pos)
    _ = _ := by push_cast; ring

/-- The square reciprocal sum starting above a positive integer `R` is at most `1/R`. -/
theorem sum_inv_sq_Ico_le {R M : ℕ} (hR : 0 < R) :
    (∑ p ∈ Ico (R + 1) M, 1 / (p : ℝ) ^ 2) ≤ 1 / (R : ℝ) := by
  by_cases hM : M ≤ R + 1
  · simp [Ico_eq_empty_of_le hM]
  let f (i : ℕ) := -(1 / ((i : ℝ) - 1))
  calc
    _ ≤ ∑ i ∈ Ico (R + 1) M, (f (i + 1) - f i) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : (1 : ℝ) < i := by
        exact_mod_cast (show 1 < i by have := (mem_Ico.mp hi).1; omega)
      have hp : (0 : ℝ) < i := by linarith
      have hs : (0 : ℝ) < i - 1 := by linarith
      simp only [f, Nat.cast_succ, add_sub_cancel_right, neg_sub_neg]
      rw [div_sub_div _ _ hs.ne' hp.ne']
      apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hs hp)).mpr
      nlinarith
    _ = f M - f (R + 1) := sum_Ico_sub f (by omega)
    _ ≤ _ := by
      have h : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_sub_neg]
      exact sub_le_self _ (one_div_nonneg.mpr (by linarith))

/-- Cover the missed squares by a finite union indexed by larger primes. -/
private theorem card_prefixPairs_noSmallSquare_le_sum (R m n : ℕ) :
    ((prefixPairs (noSmallSquare R) m n).card : ℝ) ≤
      (prefixPairs (fun u v => Squarefree (u * v)) m n).card +
        3 * (m : ℝ) * n * ∑ p ∈ (Ico (R + 1) (m * n + 1)).filter Nat.Prime,
          1 / (p : ℝ) ^ 2 := by
  classical
  let A := prefixPairs (fun u v => Squarefree (u * v)) m n
  let I := (Ico (R + 1) (m * n + 1)).filter Nat.Prime
  let B (p : ℕ) := prefixPairs (fun u v => p * p ∣ u * v) m n
  have hsub : prefixPairs (noSmallSquare R) m n ⊆ A ∪ I.biUnion B := by
    rintro ⟨u, v⟩ hx
    obtain ⟨hu, hv, hsmall⟩ := mem_prefixPairs.mp hx
    by_cases hgood : Squarefree ((u + 1) * (v + 1))
    · exact mem_union_left _ (mem_prefixPairs.mpr ⟨hu, hv, hgood⟩)
    · apply mem_union_right
      rw [Nat.squarefree_iff_prime_squarefree] at hgood
      push Not at hgood
      obtain ⟨p, hp, hdiv⟩ := hgood
      have hpR : R + 1 ≤ p := by
        by_contra! h
        exact hsmall p (by omega) hp hdiv
      have hpN := (Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v))
        (dvd_trans (dvd_mul_right p p) hdiv)).trans
        (Nat.mul_le_mul (Nat.succ_le_of_lt hu) (Nat.succ_le_of_lt hv))
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ico.mpr ⟨hpR, by omega⟩, hp⟩,
        mem_prefixPairs.mpr ⟨hu, hv, hdiv⟩⟩
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hc' : ((prefixPairs (noSmallSquare R) m n).card : ℝ) ≤
      (A.card : ℝ) + ∑ p ∈ I, ((B p).card : ℝ) := by exact_mod_cast hc
  refine hc'.trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ p ∈ I, 3 * (m : ℝ) * n / (p : ℝ) ^ 2 :=
      sum_le_sum fun p hp => card_bad_prime_rect (mem_filter.mp hp).2 m n
    _ = _ := by simp [I, mul_sum, div_eq_mul_inv]

/-- Omitting prime-square tests above `R` increases the count by at most `3*m*n/R`. -/
theorem card_prefixPairs_noSmallSquare_le {R : ℕ} (hR : 0 < R) (m n : ℕ) :
    ((prefixPairs (noSmallSquare R) m n).card : ℝ) ≤
      (prefixPairs (fun u v => Squarefree (u * v)) m n).card + 3 * (m : ℝ) * n / R := by
  refine (card_prefixPairs_noSmallSquare_le_sum R m n).trans (add_le_add_right ?_ _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by positivity)).trans (sum_inv_sq_Ico_le hR)) (by positivity)

def truncatedSquarefreeDensity (R : ℕ) : ℝ :=
  (prefixPairs (noSmallSquare R) (squarefreePeriod R) (squarefreePeriod R)).card /
    (squarefreePeriod R : ℝ) ^ 2

/-- A fixed finite set of prime tests has a limiting rectangular density. -/
private theorem tendsto_noSmallSquare (R : ℕ) {s t : ℕ → ℕ} {a b : ℝ}
    (hs : Tendsto (fun N : ℕ => (s N : ℝ) / N) atTop (𝓝 a))
    (ht : Tendsto (fun N : ℕ => (t N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => ((prefixPairs (noSmallSquare R) (s N) (t N)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (truncatedSquarefreeDensity R * a * b)) := by
  convert tendsto_periodic_prefixPairs (squarefreePeriod_pos R) (noSmallSquare_add_left R)
    (noSmallSquare_add_right R) hs ht using 2
  unfold truncatedSquarefreeDensity
  rw [div_mul_div_comm]
  ring

/-- The unit scaling ratio is eventually one. -/
private theorem tendsto_nat_index_div_self :
    Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (div_self (by exact_mod_cast hN.ne')).symm

/-- Additional prime tests can only reduce the density. -/
private theorem truncatedSquarefreeDensity_anti : Antitone truncatedSquarefreeDensity := by
  intro R R' hRR'
  have h (R : ℕ) : Tendsto (fun N : ℕ =>
      ((prefixPairs (noSmallSquare R) N N).card : ℝ) / (N : ℝ) ^ 2) atTop
        (𝓝 (truncatedSquarefreeDensity R)) := by
    simpa using tendsto_noSmallSquare R tendsto_nat_index_div_self tendsto_nat_index_div_self
  refine le_of_tendsto_of_tendsto' (h R') (h R) fun N =>
    div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_le_card (show prefixPairs (noSmallSquare R') N N ⊆
      prefixPairs (noSmallSquare R) N N from by
    rintro ⟨u, v⟩ hmem
    obtain ⟨hu, hv, ht⟩ := mem_prefixPairs.mp hmem
    exact mem_prefixPairs.mpr ⟨hu, hv, fun p hp hprime => ht p (hp.trans hRR') hprime⟩)

/-- The limiting fraction of pairs whose product is squarefree. -/
def squarefreePairDensity : ℝ := ⨅ R, truncatedSquarefreeDensity R

/-- The decreasing densities converge to their infimum. -/
private theorem tendsto_truncatedSquarefreeDensity :
    Tendsto truncatedSquarefreeDensity atTop (𝓝 squarefreePairDensity) := by
  apply tendsto_atTop_ciInf truncatedSquarefreeDensity_anti
  refine ⟨0, ?_⟩
  rintro _ ⟨R, rfl⟩
  unfold truncatedSquarefreeDensity
  positivity

/-- Squarefree products have the same limiting density in every scaled rectangle. -/
theorem tendsto_squarefree_prefixPairs {s t : ℕ → ℕ} {a b : ℝ}
    (hs : Tendsto (fun N : ℕ => (s N : ℝ) / N) atTop (𝓝 a))
    (ht : Tendsto (fun N : ℕ => (t N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ =>
      ((prefixPairs (fun u v => Squarefree (u * v)) (s N) (t N)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (squarefreePairDensity * a * b)) := by
  have h := (tendsto_truncatedSquarefreeDensity.mul_const a).mul_const b
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    have hlow := h.sub (tendsto_const_div_atTop_nhds_zero_nat (3 * a * b))
    rw [sub_zero] at hlow
    obtain ⟨R, hR₀, hR⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_order.mp hlow).1 c hc)).exists
    have hlim := (tendsto_noSmallSquare R hs ht).sub
      (((hs.const_mul 3).mul ht).div_const (R : ℝ))
    filter_upwards [(tendsto_order.mp hlim).1 c hR] with N hN
    refine hN.trans_le ?_
    have hbound := card_prefixPairs_noSmallSquare_le hR₀ (s N) (t N)
    have hrewrite : 3 * ((s N : ℝ) / N) * ((t N : ℝ) / N) / R =
        (3 * (s N : ℝ) * t N / R) / (N : ℝ) ^ 2 := by ring
    rw [hrewrite, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro c hc
    obtain ⟨R, hR⟩ := ((tendsto_order.mp h).2 c hc).exists
    filter_upwards [(tendsto_order.mp (tendsto_noSmallSquare R hs ht)).2 c hR] with N hN
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hN
    exact_mod_cast card_le_card (show prefixPairs (fun u v => Squarefree (u * v)) (s N) (t N) ⊆
        prefixPairs (noSmallSquare R) (s N) (t N) from by
      rintro ⟨u, v⟩ hmem
      obtain ⟨hu, hv, hsq⟩ := mem_prefixPairs.mp hmem
      exact mem_prefixPairs.mpr ⟨hu, hv, fun _ _ hp =>
        (Nat.squarefree_iff_prime_squarefree.mp hsq) _ hp⟩)

/-- Separate five and telescope the tail over odd integers starting at seven. -/
private theorem sum_inv_sq_odd_ge_five_le (M : ℕ) :
    (∑ p ∈ (Ico 4 M).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤ 37 / 300 := by
  classical
  let S := (Ico 4 M).filter Nat.Prime
  let f (j : ℕ) := 1 / (2 * (j : ℝ) + 1) ^ 2
  have haux {p : ℕ} (hp : p ∈ S) : 4 ≤ p ∧ p < M ∧ p = 2 * (p / 2) + 1 := by
    obtain ⟨hR, hprime⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hR
    obtain ⟨j, hj⟩ := hprime.odd_of_ne_two (by omega)
    exact ⟨h₁, h₂, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p / 2) S := by
    intro p hp q hq hpq
    change p / 2 = q / 2 at hpq
    rw [(haux hp).2.2, (haux hq).2.2, hpq]
  have himage : S.image (· / 2) ⊆ Ico 2 (max 3 M) := by
    refine image_subset_iff.mpr fun p hp => ?_
    obtain ⟨h₁, h₂, h₃⟩ := haux hp
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have htel (m : ℕ) (hm : 3 ≤ m) :
      (∑ j ∈ Ico 3 m, f j) ≤ 1 / 12 - 1 / (4 * (m : ℝ)) := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm]
      simp only [Nat.cast_succ]
      have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hd : f m ≤ 1 / (4 * (m : ℝ)) - 1 / (4 * ((m : ℝ) + 1)) := by
        calc
          _ ≤ 1 / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by field_simp; ring
      linarith
  calc
    _ = ∑ p ∈ S, f (p / 2) := by
      refine sum_congr rfl ?_
      intro p hp
      have hh : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (haux hp).2.2
      dsimp only [f]
      rw [← hh]
    _ = ∑ j ∈ S.image (· / 2), f j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ Ico 2 (max 3 M), f j :=
      sum_le_sum_of_subset_of_nonneg himage (by intro _ _ _; dsimp [f]; positivity)
    _ ≤ _ := by
      rw [sum_eq_sum_Ico_succ_bot (show 2 < max 3 M from
        lt_of_lt_of_le (by decide) (le_max_left _ _))]
      have h := htel (max 3 M) (le_max_left _ _)
      have h₀ : (0 : ℝ) ≤ 1 / (4 * (max 3 M : ℕ)) := by positivity
      have h₁ : (∑ j ∈ Ico 3 (max 3 M), f j) ≤ 1 / 12 := by linarith
      norm_num [f] at h₁ ⊢
      linarith only [h₁]

private def checksTwoAndThree (x y : ℕ) : Prop := ¬ 4 ∣ x * y ∧ ¬ 9 ∣ x * y

private instance (x y : ℕ) : Decidable (checksTwoAndThree x y) := by
  unfold checksTwoAndThree
  infer_instance

/-- Only the squares of two and three need testing here. -/
private theorem noSmallSquare_three (x y : ℕ) :
    noSmallSquare 3 x y ↔ checksTwoAndThree x y := by
  refine ⟨fun h => ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide)⟩, ?_⟩
  intro h p hp hprime
  have := hprime.two_le
  have hcases : p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl
  · exact h.1
  · exact h.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Exact count in a full period of both square tests. -/
private theorem card_checkTwoAndThree :
    (((range 36) ×ˢ (range 36)).filter fun x => checksTwoAndThree (x.1 + 1) (x.2 + 1)).card =
      480 := by
  decide

/-- The two smallest primes leave a density of ten twenty-sevenths. -/
private theorem tendsto_noSmallSquare_three :
    Tendsto (fun N : ℕ => ((prefixPairs (noSmallSquare 3) N N).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (10 / 27 : ℝ)) := by
  have hperiod (x y : ℕ) : noSmallSquare 3 (x + 36) y ↔ noSmallSquare 3 x y := by
    simp only [noSmallSquare_three, checksTwoAndThree, add_mul]
    rw [← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (by decide : (4 : ℕ) ∣ 36) y),
      ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (by decide : (9 : ℕ) ∣ 36) y)]
  have hperiod' (x y : ℕ) : noSmallSquare 3 x (y + 36) ↔ noSmallSquare 3 x y := by
    simpa only [noSmallSquare, mul_comm x] using hperiod y x
  have hcard : (prefixPairs (noSmallSquare 3) 36 36).card = 480 := by
    rw [← card_checkTwoAndThree]
    congr 1
    ext ⟨u, v⟩
    simp only [mem_prefixPairs, mem_filter, mem_product, mem_range, noSmallSquare_three, and_assoc]
  convert tendsto_periodic_prefixPairs (by decide) hperiod hperiod' tendsto_nat_index_div_self
    tendsto_nat_index_div_self using 2
  rw [hcard]
  norm_num

/-- The squarefree-product density is strictly positive. -/
theorem squarefreePairDensity_pos : 0 < squarefreePairDensity := by
  have hs : Tendsto (fun N : ℕ =>
      ((prefixPairs (fun u v => Squarefree (u * v)) N N).card : ℝ) / (N : ℝ) ^ 2) atTop
      (𝓝 squarefreePairDensity) := by
    simpa using tendsto_squarefree_prefixPairs tendsto_nat_index_div_self tendsto_nat_index_div_self
  have hlow := le_of_tendsto_of_tendsto tendsto_noSmallSquare_three (hs.add_const (37 / 100)) (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have h := card_prefixPairs_noSmallSquare_le_sum 3 N N
    have hsum := sum_inv_sq_odd_ge_five_le (N * N + 1)
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3 * (N : ℝ) * N by positivity)
    have hb := (div_le_div_of_nonneg_right (h.trans (add_le_add_right hmul _)) (sq_nonneg (N : ℝ)))
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    change _ ≤ _ + (37 / 100 : ℝ)
    refine hb.trans_eq ?_
    rw [add_div]
    congr 1
    field_simp
    ring)
  linarith

/-- A scaled squarefree-product rectangle with the prime `p` excluded from both coordinates. -/
def primeAvoidingBox (p : ℕ) (a b : ℝ) (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (prefixPairs (fun u v => Squarefree (u * v)) ⌊a / 2 * N⌋₊ ⌊b * N⌋₊).filter
    fun x => ⌊b / 2 * N⌋₊ ≤ x.2 ∧ ¬ p ∣ x.1 + 1 ∧ ¬ p ∣ x.2 + 1

/-- The coordinates in the box satisfy its bounds, squarefreeness and prime exclusions. -/
theorem mem_primeAvoidingBox {p u v N : ℕ} {a b : ℝ} :
    (u, v) ∈ primeAvoidingBox p a b N ↔ u < ⌊a / 2 * N⌋₊ ∧ v < ⌊b * N⌋₊ ∧
      ⌊b / 2 * N⌋₊ ≤ v ∧ Squarefree ((u + 1) * (v + 1)) ∧ ¬ p ∣ u + 1 ∧ ¬ p ∣ v + 1 := by
  classical
  simp only [primeAvoidingBox, mem_filter, mem_prefixPairs]
  tauto

/-- Remove the lower half of the box and the two sets of multiples. -/
private theorem card_primeAvoidingBox_lower (p : ℕ) (hp : 0 < p) (a b : ℝ) (N : ℕ) :
    ((prefixPairs (fun u v => Squarefree (u * v)) ⌊a / 2 * N⌋₊ ⌊b * N⌋₊).card : ℝ) ≤
      (primeAvoidingBox p a b N).card +
        (prefixPairs (fun u v => Squarefree (u * v)) ⌊a / 2 * N⌋₊ ⌊b / 2 * N⌋₊).card +
        2 * (⌊a / 2 * N⌋₊ : ℝ) * (⌊b * N⌋₊ : ℝ) / p := by
  classical
  let s : ℕ := ⌊a / 2 * N⌋₊
  let t : ℕ := ⌊b * N⌋₊
  let r : ℕ := ⌊b / 2 * N⌋₊
  let A := primeAvoidingBox p a b N
  let B := prefixPairs (fun u v => Squarefree (u * v)) s r
  let C := prefixPairs (fun u _ => p ∣ u) s t
  let D := prefixPairs (fun _ v => p ∣ v) s t
  have hsub : prefixPairs (fun u v => Squarefree (u * v)) s t ⊆ A ∪ B ∪ C ∪ D := by
    rintro ⟨u, v⟩ h
    obtain ⟨hu, hv, hsq⟩ := mem_prefixPairs.mp h
    by_cases hr : v < r
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_prefixPairs.mpr ⟨hu, hr, hsq⟩)))
    by_cases hpu : p ∣ u + 1
    · exact mem_union_left _ (mem_union_right _ (mem_prefixPairs.mpr ⟨hu, hv, hpu⟩))
    by_cases hpv : p ∣ v + 1
    · exact mem_union_right _ (mem_prefixPairs.mpr ⟨hu, hv, hpv⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_primeAvoidingBox.mpr
      ⟨hu, hv, le_of_not_gt hr, hsq, hpu, hpv⟩)))
  have hc : C.card = s / p * t := by
    have h := congrArg Finset.card (prefixPairs_sep (fun u => p ∣ u) (fun _ => True) s t)
    simpa [C, @card_filter_range_succ_dvd s p (Classical.decPred _)] using h
  have hd : D.card = s * (t / p) := by
    have h := congrArg Finset.card (prefixPairs_sep (fun _ => True) (fun v => p ∣ v) s t)
    simpa [D, @card_filter_range_succ_dvd t p (Classical.decPred _)] using h
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [hc, hd] at hle
  have hreal : ((prefixPairs (fun u v => Squarefree (u * v)) s t).card : ℝ) ≤
      (A.card : ℝ) + B.card + ((s / p : ℕ) : ℝ) * t + s * ((t / p : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hdiv (x : ℕ) : ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / p :=
    (le_div_iff₀ (by exact_mod_cast hp)).mpr (by exact_mod_cast Nat.div_mul_le_self x p)
  have hbound := add_le_add (mul_le_mul_of_nonneg_right (hdiv s) (by positivity : 0 ≤ (t : ℝ)))
    (mul_le_mul_of_nonneg_left (hdiv t) (by positivity : 0 ≤ (s : ℝ)))
  have heq : (s : ℝ) / p * t + s * ((t : ℝ) / p) = 2 * s * t / p := by ring
  rw [heq] at hbound
  linarith

/-- Excluding a sufficiently large prime leaves a uniform positive count in the box. -/
theorem eventually_card_primeAvoidingBox {p : ℕ} (hp : 0 < p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlarge : 8 / squarefreePairDensity < (p : ℝ)) :
    ∀ᶠ N : ℕ in atTop, squarefreePairDensity / 16 * a * b ≤
      ((primeAvoidingBox p a b N).card : ℝ) / (N : ℝ) ^ 2 := by
  let s (N : ℕ) := ⌊a / 2 * N⌋₊
  let t (N : ℕ) := ⌊b * N⌋₊
  let r (N : ℕ) := ⌊b / 2 * N⌋₊
  have hfloor (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun N : ℕ => (⌊c * N⌋₊ : ℝ) / N) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => (s N : ℝ) / N) atTop (𝓝 (a / 2)) := hfloor _ (by positivity)
  have ht : Tendsto (fun N : ℕ => (t N : ℝ) / N) atTop (𝓝 b) := hfloor _ hb.le
  have hr : Tendsto (fun N : ℕ => (r N : ℝ) / N) atTop (𝓝 (b / 2)) := hfloor _ (by positivity)
  have hlim := (tendsto_squarefree_prefixPairs hs ht).sub
    ((tendsto_squarefree_prefixPairs hs hr).add (((hs.const_mul 2).mul ht).div_const (p : ℝ)))
  have hconst : squarefreePairDensity / 16 * a * b < squarefreePairDensity * (a / 2) * b -
      (squarefreePairDensity * (a / 2) * (b / 2) + 2 * (a / 2) * b / (p : ℝ)) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hsmall : (1 : ℝ) / p < squarefreePairDensity / 8 := by
      rw [div_lt_div_iff₀ hp' (by norm_num), one_mul, mul_comm squarefreePairDensity]
      exact (div_lt_iff₀ squarefreePairDensity_pos).mp hlarge
    have hab := mul_pos ha hb
    have h := mul_lt_mul_of_pos_right hsmall hab
    have hh : a * b / (p : ℝ) < squarefreePairDensity * (a * b) / 8 := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    rw [show 2 * (a / 2) = a by ring]
    linarith only [hh, mul_pos squarefreePairDensity_pos hab]
  filter_upwards [(tendsto_order.mp hlim).1 _ hconst] with N hN
  refine hN.le.trans ?_
  have hcount := card_primeAvoidingBox_lower p hp a b N
  have hre : 2 * ((s N : ℝ) / N) * ((t N : ℝ) / N) / p =
      (2 * (s N : ℝ) * t N / p) / (N : ℝ) ^ 2 := by ring
  rw [hre, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end

end Problem34
