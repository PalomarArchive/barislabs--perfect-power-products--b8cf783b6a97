module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Counting a periodic predicate in finite rectangles by comparison with full periods. -/

namespace Problem34

open Filter Finset
open scoped BigOperators Topology

noncomputable section

/-- Pairs in `[1,m] × [1,n]` satisfying the given predicate, indexed from zero. -/
def prefixPairs (P : ℕ → ℕ → Prop) (m n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range m) ×ˢ (range n)).filter fun x => P (x.1 + 1) (x.2 + 1)

/-- Membership in the positive rectangle of pairs, using zero-based indices. -/
theorem mem_prefixPairs {P : ℕ → ℕ → Prop} {m n u v : ℕ} :
    (u, v) ∈ prefixPairs P m n ↔ u < m ∧ v < n ∧ P (u + 1) (v + 1) := by
  classical
  simp [prefixPairs, and_assoc]

/-- The sets of pairs are monotone in both cutoffs. -/
theorem prefixPairs_mono {P : ℕ → ℕ → Prop} {m m' n n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') : prefixPairs P m n ⊆ prefixPairs P m' n' := by
  rintro ⟨u, v⟩ h
  obtain ⟨hu, hv, hP⟩ := mem_prefixPairs.mp h
  exact mem_prefixPairs.mpr ⟨hu.trans_le hm, hv.trans_le hn, hP⟩

/-- A whole number of periods repeats the same sum. -/
private theorem sum_range_mul_periodic {g : ℕ → ℕ} {q : ℕ} (h : Function.Periodic g q) (r : ℕ) :
    (∑ x ∈ range (r * q), g x) = r * ∑ x ∈ range q, g x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    have hshift (x : ℕ) : g (r * q + x) = g x := by
      simpa [add_comm] using (h.nsmul r) x
    simp [hshift]

/-- A rectangle with side lengths that are multiples of the period contains whole copies. -/
theorem card_prefixPairs_mul_periodic {P : ℕ → ℕ → Prop} {q : ℕ}
    (h₁ : ∀ x y, P (x + q) y ↔ P x y) (h₂ : ∀ x y, P x (y + q) ↔ P x y)
    (m n : ℕ) : (prefixPairs P (m * q) (n * q)).card = m * n * (prefixPairs P q q).card := by
  classical
  let g (x y : ℕ) : ℕ := if P (x + 1) (y + 1) then 1 else 0
  have hg₁ (y : ℕ) : Function.Periodic (fun x => g x y) q := by
    intro x
    change g (x + q) y = g x y
    unfold g
    rw [add_right_comm, h₁]
  have hg₂ (x : ℕ) : Function.Periodic (g x) q := by
    intro y
    unfold g
    rw [add_right_comm, h₂]
  have hcard (s t : ℕ) : (prefixPairs P s t).card = ∑ x ∈ range s, ∑ y ∈ range t, g x y := by
    simp only [prefixPairs, card_filter, sum_product, g]
  have hperiod : Function.Periodic (fun x => ∑ y ∈ range q, g x y) q :=
    fun x => sum_congr rfl (fun y _ => hg₁ y x)
  rw [hcard, hcard]
  simp_rw [sum_range_mul_periodic (hg₂ _), ← mul_sum, sum_range_mul_periodic hperiod]
  ac_rfl

/-- Integer division by a fixed positive denominator divides the limiting normalised value. -/
theorem tendsto_cast_nat_div_by_index {s : ℕ → ℕ} {q : ℕ} (hq : 0 < q) {a : ℝ}
    (hs : Tendsto (fun N : ℕ => (s N : ℝ) / N) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => ((s N / q : ℕ) : ℝ) / N) atTop (𝓝 (a / q)) := by
  have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h₁ : Tendsto (fun N : ℕ => ((s N : ℝ) / N) / q - 1 / N) atTop (𝓝 (a / q)) := by
    simpa using (hs.div_const (q : ℝ)).sub hzero
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine h₁.squeeze' (hs.div_const (q : ℝ)) (Eventually.of_forall fun N => ?_)
    (Eventually.of_forall fun N => ?_)
  · have hdiv : s N < (s N / q + 1) * q :=
      (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
    rw [div_right_comm, ← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sub_le_iff_le_add.mpr ((div_le_iff₀ hq').mpr (by exact_mod_cast hdiv.le))
  · rw [div_right_comm (s N : ℝ)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (le_div_iff₀ hq').mpr (by exact_mod_cast Nat.div_mul_le_self (s N) q)

/-- The limiting density in scaled rectangles is the density in one period. -/
theorem tendsto_periodic_prefixPairs {P : ℕ → ℕ → Prop} {q : ℕ} (hq : 0 < q)
    (h₁ : ∀ x y, P (x + q) y ↔ P x y) (h₂ : ∀ x y, P x (y + q) ↔ P x y)
    {s t : ℕ → ℕ} {a b : ℝ}
    (hs : Tendsto (fun N : ℕ => (s N : ℝ) / N) atTop (𝓝 a))
    (ht : Tendsto (fun N : ℕ => (t N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => ((prefixPairs P (s N) (t N)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (a / q * (b / q) * (prefixPairs P q q).card)) := by
  have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hs₀ := tendsto_cast_nat_div_by_index hq hs
  have ht₀ := tendsto_cast_nat_div_by_index hq ht
  have hs₁ : Tendsto (fun N : ℕ => ((s N / q + 1 : ℕ) : ℝ) / N) atTop (𝓝 (a / q)) := by
    simpa [Nat.cast_add, add_div] using hs₀.add hzero
  have ht₁ : Tendsto (fun N : ℕ => ((t N / q + 1 : ℕ) : ℝ) / N) atTop (𝓝 (b / q)) := by
    simpa [Nat.cast_add, add_div] using ht₀.add hzero
  have hlim {s t : ℕ → ℕ} (hs : Tendsto (fun N : ℕ => (s N : ℝ) / N) atTop (𝓝 (a / q)))
      (ht : Tendsto (fun N : ℕ => (t N : ℝ) / N) atTop (𝓝 (b / q))) :
      Tendsto (fun N : ℕ => ((prefixPairs P (s N * q) (t N * q)).card : ℝ) / (N : ℝ) ^ 2)
        atTop (𝓝 (a / q * (b / q) * (prefixPairs P q q).card)) := by
    convert (hs.mul ht).mul_const ((prefixPairs P q q).card : ℝ) using 1
    funext N
    rw [card_prefixPairs_mul_periodic h₁ h₂, Nat.cast_mul, Nat.cast_mul]
    ring
  refine (hlim hs₀ ht₀).squeeze' (hlim hs₁ ht₁) ?_ ?_
  · exact Filter.Eventually.of_forall fun N => div_le_div_of_nonneg_right (by
      exact_mod_cast card_le_card (prefixPairs_mono (P := P) (Nat.div_mul_le_self (s N) q)
        (Nat.div_mul_le_self (t N) q))) (sq_nonneg _)
  · have hbound (r : ℕ) : r ≤ (r / q + 1) * q :=
      ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)).le
    exact Filter.Eventually.of_forall fun N => div_le_div_of_nonneg_right (by
      exact_mod_cast card_le_card (prefixPairs_mono (P := P) (hbound (s N)) (hbound (t N))))
      (sq_nonneg _)

end

end Problem34
