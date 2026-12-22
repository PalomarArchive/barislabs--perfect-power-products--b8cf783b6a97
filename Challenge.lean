module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Perfect-power products and Problem 34

Fix natural numbers `1 < k < d`. Delete as few integers as possible from `[1,n]`
so that no `k` remaining factors have product a perfect `d`th power. We allow
either only tuples with distinct entries or all tuples, including repeated entries.
The all-equal blocks of size `d` exempted in the repeated-factor formulation of
the source cannot occur when `k < d`.

The first theorem classifies the ratios of the two deletion counts to `n^(k/d)`.
It uses the minimum over `0 < y ≤ 1` of `(∑ j = 0 .. d-k, y^j) y^(-(d-k)/k)`.
Below 2 the ratio tends to zero. Above 2 it tends to infinity.
At 2 both ratios tend to the same positive cube-pair constant, and this occurs
exactly for `k = 2`, `d = 3`. The other two theorems give the individual and joint
two-sided bounds from this classification, including the joint formulation in
Fleiner, Juhász, Kövér, Pach and Sándor, Problem 34.
-/

@[expose] public section

namespace Problem34

open Finset Filter Set
open scoped BigOperators Topology

noncomputable section

/-- Whether the forbidden tuples must have distinct entries. -/
inductive TupleKind where
  | distinct
  | repeated

/-- A tuple forbidden by the product equation and the specified distinctness requirement. -/
def Forbidden (kind : TupleKind) (d : ℕ) {k : ℕ} (a : Fin k → ℕ) : Prop :=
  (∃ x : ℕ, ∏ i, a i = x ^ d) ∧
    match kind with
    | .distinct => Function.Injective a
    | .repeated => True

/-- No forbidden tuple takes all its values in `S`. -/
def Avoids (kind : TupleKind) (k d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a : Fin k → ℕ, (∀ i, a i ∈ S) → ¬ Forbidden kind d a

/-- A deletion set lies in `[1,n]` and leaves a set that avoids all forbidden tuples. -/
def IsDeletion (kind : TupleKind) (k d n : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ Finset.Icc 1 n ∧ Avoids kind k d (Finset.Icc 1 n \ D)

theorem exists_deletion (kind : TupleKind) (k d n : ℕ) (hk : 0 < k) :
    ∃ m, ∃ D : Finset ℕ, IsDeletion kind k d n D ∧ D.card = m := by
  refine ⟨(Finset.Icc 1 n).card, Finset.Icc 1 n, ⟨Finset.Subset.refl _, ?_⟩, rfl⟩
  intro a ha _
  simpa using ha ⟨0, hk⟩

/-- The smallest number of deletions that leaves no forbidden tuple in `[1,n]`. -/
noncomputable def deletionCount (kind : TupleKind) (k d n : ℕ) (hk : 0 < k) : ℕ := by
  classical
  exact Nat.find (exists_deletion kind k d n hk)

/-- The geometric sum for exponent gap `q`. -/
def geomSum (q : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range (q + 1), y ^ j

/-- The quantity minimised to define the threshold. -/
noncomputable def thresholdValue (k q : ℕ) (y : ℝ) : ℝ :=
  geomSum q y * y ^ (-(q : ℝ) / (k : ℝ))

/-- The real threshold separating the two asymptotic regimes. -/
noncomputable def threshold (k q : ℕ) : ℝ :=
  sInf (thresholdValue k q '' Ioc 0 1)

/-- Pairs in the positive rectangle, stored with zero-based coordinates. -/
def prefixPairs (P : ℕ → ℕ → Prop) (m n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range m) ×ˢ (range n)).filter fun x => P (x.1 + 1) (x.2 + 1)

/-- The squarefree-product condition truncated to primes at most `R`. -/
def noSmallSquare (R x y : ℕ) : Prop :=
  ∀ p ≤ R, p.Prime → ¬ p * p ∣ x * y

/-- A period for the squarefree-product condition truncated at `R`. -/
def squarefreePeriod (R : ℕ) : ℕ := 2 * R.factorial ^ 2

/-- The fraction passing the truncated prime-square tests in one period. -/
def truncatedSquarefreeDensity (R : ℕ) : ℝ :=
  (prefixPairs (noSmallSquare R) (squarefreePeriod R) (squarefreePeriod R)).card /
    (squarefreePeriod R : ℝ) ^ 2

/-- The limiting fraction of pairs whose product is squarefree. -/
def squarefreePairDensity : ℝ := ⨅ R, truncatedSquarefreeDensity R

/-- The contribution of the slice with common factor `t` to the cube-pair limit. -/
def sliceLimit (t : ℕ) : ℝ :=
  3 * squarefreePairDensity / (2 * (t : ℝ) ^ 2)

/-- The common normalised limiting count for distinct and repeated cube pairs. -/
def cubePairLimit : ℝ := ∑' t, sliceLimit t

/-- The deletion count divided by the proposed scale `n^(k/d)`. -/
noncomputable def deletionRatio (kind : TupleKind) (k d : ℕ) (hk : 0 < k) (n : ℕ) : ℝ :=
  (deletionCount kind k d n hk : ℝ) / (n : ℝ) ^ ((k : ℝ) / d)

/-- The trichotomy for every fixed `1 < k < d` and both deletion problems. -/
theorem problem34_limit_classification (kind : TupleKind) {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    (threshold k (d - k) < 2 →
      Tendsto (deletionRatio kind k d (Nat.lt_trans Nat.zero_lt_one hk)) atTop (𝓝 0)) ∧
    (2 < threshold k (d - k) →
      Tendsto (deletionRatio kind k d (Nat.lt_trans Nat.zero_lt_one hk)) atTop atTop) ∧
    (threshold k (d - k) = 2 ↔ k = 2 ∧ d = 3) ∧
    (threshold k (d - k) = 2 → 0 < cubePairLimit ∧
      Tendsto (deletionRatio kind k d (Nat.lt_trans Nat.zero_lt_one hk))
        atTop (𝓝 cubePairLimit)) := by
  sorry

/-- For either version, `Θ(n^(k/d))` holds exactly for pairs and cubes. -/
theorem problem34_theta_iff (kind : TupleKind) {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) / d) ≤ deletionCount kind k d n (Nat.lt_trans Nat.zero_lt_one hk) ∧
        (deletionCount kind k d n (Nat.lt_trans Nat.zero_lt_one hk) : ℝ) ≤
          C * (n : ℝ) ^ ((k : ℝ) / d)) ↔
      k = 2 ∧ d = 3 := by
  sorry

/-- The joint chain of inequalities in the published question holds exactly for pairs and cubes. -/
theorem problem34_published_iff {k d : ℕ} (hk : 1 < k) (hd : k < d) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) / d) ≤
        deletionCount .distinct k d n (Nat.lt_trans Nat.zero_lt_one hk) ∧
        deletionCount .distinct k d n (Nat.lt_trans Nat.zero_lt_one hk) ≤
          deletionCount .repeated k d n (Nat.lt_trans Nat.zero_lt_one hk) ∧
        (deletionCount .repeated k d n (Nat.lt_trans Nat.zero_lt_one hk) : ℝ) ≤
          C * (n : ℝ) ^ ((k : ℝ) / d)) ↔
      k = 2 ∧ d = 3 := by
  sorry

end

end Problem34
