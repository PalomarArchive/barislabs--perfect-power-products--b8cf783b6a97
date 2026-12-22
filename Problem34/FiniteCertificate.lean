module

public import Problem34.LogCertificate
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Exact rational certificates for the least-gap cases below 400. The
checker brackets the minimiser on a grid of denominator 1000. It uses
bisection for gaps below twelve and a direct estimate otherwise. It then
bounds the contributions of up to twelve orbits from below. -/

open Finset

namespace Problem34

/-- The cleared mean polynomial at `a/b`. -/
def integerMeanSign (k q a b : ℕ) : ℤ :=
  let k' : ℤ := k
  let q' : ℤ := q
  let a' : ℤ := a
  let b' : ℤ := b
  (k' * a' - q' * (b' - a')) * b' ^ (q + 1) +
    (q' * (b' - a') - k' * ((q' + 1) * b' - q' * a')) * a' ^ (q + 1)

/-- Bisect a rational bracket on the denominator-1000 grid. -/
def searchBracket (k q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, u => (l, u)
  | n + 1, l, u =>
    if l + 1 ≥ u then (l, u) else
      let m := (l + u) / 2
      if integerMeanSign k q m 1000 < 0 then searchBracket k q n m u else searchBracket k q n l m

/-- The lower and upper grid indices for the rational minimum bracket. -/
def finiteGapBracket (k q : ℕ) : ℕ × ℕ :=
  if q < 12 then searchBracket k q 10 0 1000 else
    let a := 1000 * q / (k + q)
    (a, a + 1)

/-- The first factor count that can occur for the specified least positive gap. -/
def finiteGapFirst (q : ℕ) : ℕ :=
  if q = 2 then 3 else if q ≤ 5 then 3 * (q - 1) + 1 else 17 * (q - 1) / 5 + 1

/-- The last label used explicitly in the finite certificate. -/
def finiteOrbitCap (q : ℕ) : ℕ := min q 12

/-- A lower bound on one high orbit weight from the bracket. -/
def finiteOrbitLower (k q j : ℕ) (l u : ℚ) : ℚ :=
  (k : ℚ) * l ^ j * (1 - u) / (↑(q / j) : ℚ)

/-- An upper bound on one high orbit weight from the bracket. -/
def finiteOrbitUpper (k q j : ℕ) (l u : ℚ) : ℚ :=
  (k : ℚ) * u ^ j / ((∑ i ∈ range (finiteOrbitCap q + 1), l ^ i) * (↑(q / j) : ℚ))

/-- A geometric bound for the discarded high orbit weights. -/
def finiteOrbitTail (k q : ℕ) (u : ℚ) : ℚ :=
  if q ≤ 12 then 0 else (k : ℚ) * u ^ (finiteOrbitCap q + 1) / (1 - u)

/-- Bounds for the residual orbit at label one. -/
def finiteResidualLower (k q : ℕ) (l u : ℚ) : ℚ :=
  1 - (∑ j ∈ Icc 2 (finiteOrbitCap q), finiteOrbitUpper k q j l u) - finiteOrbitTail k q u

/-- The upper bound on the residual orbit ignores the omitted tail. -/
def finiteResidualUpper (k q : ℕ) (l u : ℚ) : ℚ :=
  1 - ∑ j ∈ Icc 2 (finiteOrbitCap q), finiteOrbitLower k q j l u

/-- The binomial-product size lower bound, computed by descending factorials. -/
def finiteOrbitSize (k q j : ℕ) : ℕ :=
  Nat.fast_choose k (q / j) * Nat.fast_choose (k - q / j) (q % j)

/-- Larger gaps have enough slack to use only the power-of-two factor. -/
def finiteLogLower (q : ℕ) (x : ℚ) : ℚ :=
  if 100 ≤ q then rationalLogPow2Lower x else rationalLogLower x

/-- Both logarithm checks use sound lower bounds. -/
theorem finiteLogLower_le_log (q : ℕ) {x : ℚ} (hx : 1 ≤ x) :
    (finiteLogLower q x : ℝ) ≤ Real.log (x : ℝ) := by
  unfold finiteLogLower
  split_ifs
  · exact rationalLogPow2Lower_le_log hx
  · exact rationalLogLower_le_log hx

/-- Executable lower bound on the joint entropy of the orbit mixture. -/
def finiteEntropyLower (k q : ℕ) (l u : ℚ) : ℚ :=
  finiteResidualLower k q l u *
    finiteLogLower q (finiteOrbitSize k q 1 / finiteResidualUpper k q l u) +
    ∑ j ∈ Icc 2 (finiteOrbitCap q), finiteOrbitLower k q j l u *
      finiteLogLower q (finiteOrbitSize k q j / finiteOrbitUpper k q j l u)

/-- Check each of the explicitly retained high orbit weight bounds. -/
def finiteOrbitCheck (k q : ℕ) (l u : ℚ) : Bool :=
  @decide (∀ j ∈ Icc 2 (finiteOrbitCap q),
    0 < finiteOrbitLower k q j l u ∧ finiteOrbitUpper k q j l u ≤ 1)
    Finset.decidableDforallFinset

/-- The rational conditions checked for each possible finite least-gap case. -/
def finiteGapCheck (k q : ℕ) : Bool :=
  let (a,b) := finiteGapBracket k q
  let l : ℚ := a / 1000
  let u : ℚ := b / 1000
  decide (0 < a ∧ a < b ∧ b < 1000 ∧ integerMeanSign k q a 1000 < 0 ∧
    0 ≤ integerMeanSign k q b 1000 ∧
    0 < finiteResidualLower k q l u ∧ finiteResidualUpper k q l u ≤ 1 ∧
    finiteOrbitCheck k q l u = true ∧
    (k : ℚ) / 2 - 1 + 694 / 1000 < finiteEntropyLower k q l u)

/-- Check all candidate factor counts for one least-gap row. -/
def finiteRowCheck (q : ℕ) : Bool :=
  (List.range' (finiteGapFirst q) (341 * q / 100 + 1 - finiteGapFirst q)).all
    (fun k => finiteGapCheck k q)

/-- Check all candidate factor counts for rows from `a` through `b`. -/
def finiteRowsCheck (a b : ℕ) : Bool :=
  (List.range' a (b + 1 - a)).all finiteRowCheck

/-- The block check covers each listed candidate. -/
theorem finiteGapCheck_of_rows {a b k q : ℕ} (h : finiteRowsCheck a b = true)
    (ha : a ≤ q) (hb : q ≤ b) (hk : k ∈ Icc (finiteGapFirst q) (341 * q / 100)) :
    finiteGapCheck k q = true := by
  have hq : q ∈ List.range' a (b + 1 - a) := List.mem_range'_1.mpr ⟨ha, by omega⟩
  have hrow := List.all_eq_true.mp h q hq
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  exact List.all_eq_true.mp hrow k (List.mem_range'_1.mpr ⟨hlo, by omega⟩)

end Problem34
