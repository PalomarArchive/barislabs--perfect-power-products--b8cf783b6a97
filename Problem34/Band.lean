module

public import Problem34.Box
public import Problem34.Marks

@[expose] public section

/-!
# Reducing the upper bound to two weighted sums

The deletion test implies a cost at most kX for X = log N and n = N^(k+q).
Below kX − T a row has large weight. In the remaining band the product of
the two marks is at least X² / 64. The two estimates are combined pointwise.
-/

open Real Finset
namespace Problem34
noncomputable section
open scoped Classical

/-- The two short windows for a remaining row. -/
def InBand (k q : ℕ) (X T C L : ℝ) : Prop :=
  (k : ℝ) * X - T ≤ C ∧ C ≤ k * X ∧ (k + q : ℕ) * X - 2 * T ≤ L ∧ L ≤ (k + q : ℕ) * X

/-- Marked weight of an exponent vector, restricted to the two windows. -/
def markedWeight (k q : ℕ) (B X T : ℝ) (P : Finset ℕ) (e : ℕ → ℕ) :=
  if InBand k q X T (vectorCost k q B P e) (vectorLog P e) then
    (∑ p ∈ P, singleMark p (e p)) * (∑ p ∈ P, multiMark p (e p)) *
      exp (-vectorCost k q B P e)
  else 0

/-- Marked weights are nonnegative on sets of positive integers. -/
theorem markedWeight_nonneg (k q : ℕ) (B X T : ℝ) {P : Finset ℕ}
    (hp : ∀ p ∈ P, 0 < p) (e : ℕ → ℕ) : 0 ≤ markedWeight k q B X T P e := by
  have hl (p : ℕ) (h : p ∈ P) : 0 ≤ log p := log_nonneg (by exact_mod_cast hp p h)
  unfold markedWeight
  split
  · refine mul_nonneg (mul_nonneg (sum_nonneg ?_) (sum_nonneg ?_)) (exp_pos _).le
    · intro p h
      exact ite_nonneg (hl p h) le_rfl
    · intro p h
      exact ite_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg _) (hl p h))
  · exact le_rfl

/-- On the low-cost set one of the two weights covers the cost of deleting a row. -/
theorem deletion_charge {k q : ℕ} (hq : 0 < q) (hqk : q < k)
    {B X T : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X) (hT : 0 ≤ T)
    (hsmall : 8 * (k + q : ℕ) * T ≤ X) {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    {e : ℕ → ℕ} (hc : (k + q : ℕ) * vectorCost k q B P e ≤ (k : ℝ) * vectorLog P e)
    (hl : vectorLog P e ≤ (k + q : ℕ) * X) :
    X ^ 2 * exp (-(k : ℝ) * X) ≤
      X ^ 2 * exp (-T) * exp (-vectorCost k q B P e) + 64 * markedWeight k q B X T P e := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hq.trans hqk
  have hd : (0 : ℝ) < (k + q : ℕ) := by positivity
  by_cases h : (k : ℝ) * X - T ≤ vectorCost k q B P e
  · have hu : vectorCost k q B P e ≤ k * X := by
      apply le_of_mul_le_mul_left _ hd
      linarith [mul_le_mul_of_nonneg_left hl hk.le]
    have hlow : (k + q : ℕ) * X - 2 * T ≤ vectorLog P e := by
      have hdk : ((k + q : ℕ) : ℝ) ≤ 2 * k := by
        push_cast
        linarith [show (q : ℝ) ≤ k by exact_mod_cast hqk.le]
      apply le_of_mul_le_mul_left _ hk
      linarith [mul_le_mul_of_nonneg_left h hd.le, mul_le_mul_of_nonneg_right hdk hT]
    obtain ⟨h₁, h₂⟩ := marks_large hq hqk hB hp e hX hT hsmall h hu hlow hl
    have hband : InBand k q X T (vectorCost k q B P e) (vectorLog P e) := ⟨h, hu, hlow, hl⟩
    rw [markedWeight, if_pos hband]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_assoc]
    have hm : X ^ 2 ≤ 64 * ((∑ p ∈ P, singleMark p (e p)) * ∑ p ∈ P, multiMark p (e p)) := by
      linarith [mul_le_mul h₁ h₂ hX (hX.trans h₁)]
    exact mul_le_mul hm (exp_le_exp.mpr (by linarith)) (exp_pos _).le ((sq_nonneg _).trans hm)
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (markedWeight_nonneg _ _ _ _ _ hp e))
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sq_nonneg _)

end
end Problem34
