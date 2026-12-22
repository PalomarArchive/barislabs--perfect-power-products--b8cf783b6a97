module

public import Problem34.Band

@[expose] public section

/-!
# Erasing two marked primes

Fix the two primes and the exponent at the second. Erasing their contributions
is injective on that fibre. Extending the resulting sum to the entire exponent
box separates the unmarked weight from the remaining two-prime estimate.
-/

open Finset Real
namespace Problem34
noncomputable section
open scoped Classical

private def eraseMarks (p r : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = p ∨ i = r then 0 else e i

/-- Setting two coordinates to zero preserves membership in the exponent box. -/
private theorem erase_mem {P : Finset ℕ} {m : ℕ} {e : ℕ → ℕ}
    (h : e ∈ exponentBox P m) (p r : ℕ) : eraseMarks p r e ∈ exponentBox P m := by
  obtain ⟨h₁, h₂⟩ := mem_exponentBox.mp h
  refine mem_exponentBox.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold eraseMarks
    split <;> first | exact Nat.zero_le _ | exact h₁ i hi
  · simp [eraseMarks, h₂ i hi]

/-- Restore the two erased summands. -/
private theorem erase_sum (f : ℕ → ℕ → ℝ) (hf : ∀ i, f i 0 = 0)
    {P : Finset ℕ} {p r : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hne : p ≠ r) (e : ℕ → ℕ) :
    (∑ i ∈ P, f i (eraseMarks p r e i)) + f p (e p) + f r (e r) = ∑ i ∈ P, f i (e i) := by
  have H : (∑ i ∈ P, (f i (eraseMarks p r e i) + (if i = p then f p (e p) else 0) +
      (if i = r then f r (e r) else 0))) = ∑ i ∈ P, f i (e i) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = p
    · subst i
      simp [eraseMarks, hne, hf]
    by_cases hj : i = r
    · subst i
      simp [eraseMarks, hi, hf]
    simp [eraseMarks, hi, hj]
  simpa [sum_add_distrib, hp, hr] using H

/-- Contribution of two marked primes for given unmarked cost C and logarithm L. -/
def markPair (k q : ℕ) (B X T C L : ℝ) (p r j : ℕ) : ℝ :=
  if InBand k q X T (C + primeCost k q B p 1 + primeCost k q B r j)
      (L + log p + j * log r) then
    (log p * exp (-primeCost k q B p 1)) *
      (j * log r * exp (-primeCost k q B r j))
  else 0

/-- Pair contributions are nonnegative. -/
theorem markPair_nonneg (k q : ℕ) (B X T C L : ℝ) {p r : ℕ}
    (hp : 0 < p) (hr : 0 < r) (j : ℕ) : 0 ≤ markPair k q B X T C L p r j := by
  have h₁ : 0 ≤ log p := log_nonneg (by exact_mod_cast hp)
  have h₂ : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
  unfold markPair
  split <;> positivity

private def pairTerm (k q : ℕ) (B X T : ℝ) (P : Finset ℕ) (p r : ℕ) (e : ℕ → ℕ) :=
  if InBand k q X T (vectorCost k q B P e) (vectorLog P e) then
    singleMark p (e p) * multiMark r (e r) * exp (-vectorCost k q B P e)
  else 0

/-- On a fixed fibre the unmarked and marked contributions factor. -/
private theorem pairTerm_eq (k q : ℕ) (B X T : ℝ) {P : Finset ℕ} {p r j : ℕ}
    (hp : p ∈ P) (hr : r ∈ P) (hj : 2 ≤ j) {e : ℕ → ℕ} (h₁ : e p = 1) (h₂ : e r = j) :
    let u := eraseMarks p r e
    pairTerm k q B X T P p r e = exp (-vectorCost k q B P u) *
      markPair k q B X T (vectorCost k q B P u) (vectorLog P u) p r j := by
  intro u
  have hne : p ≠ r := by rintro rfl; omega
  have hc : vectorCost k q B P u + primeCost k q B p 1 + primeCost k q B r j =
      vectorCost k q B P e := by
    simpa only [h₁, h₂, vectorCost, u] using erase_sum (primeCost k q B)
      (by simp [primeCost, primeLoad]) hp hr hne e
  have hl : vectorLog P u + log p + j * log r = vectorLog P e := by
    simpa only [h₁, h₂, Nat.cast_one, one_mul, vectorLog, u] using
      erase_sum (fun i v => (v : ℝ) * log i) (by simp) hp hr hne e
  rw [pairTerm, markPair, hc, hl]
  split
  · rw [singleMark, multiMark, h₁, h₂, if_pos rfl, if_neg (show j ≠ 1 by omega),
      ← hc, neg_add, neg_add, exp_add, exp_add]
    ring
  · simp

/-- Erasure is injective when both marked exponents are fixed. -/
private theorem fibre_bound (k q m : ℕ) (B X T : ℝ) {P : Finset ℕ} {p r j : ℕ}
    (hp : p ∈ P) (hr : r ∈ P) (hP : ∀ i ∈ P, 0 < i) (hj : 2 ≤ j) :
    (∑ e ∈ (exponentBox P m).filter (fun e => e p = 1 ∧ e r = j),
      pairTerm k q B X T P p r e) ≤
    ∑ u ∈ exponentBox P m, exp (-vectorCost k q B P u) *
      markPair k q B X T (vectorCost k q B P u) (vectorLog P u) p r j := by
  let S := (exponentBox P m).filter (fun e => e p = 1 ∧ e r = j)
  have hs : S.image (eraseMarks p r) ⊆ exponentBox P m :=
    image_subset_iff.mpr fun _ he => erase_mem (mem_filter.mp he).1 p r
  have hinj : Set.InjOn (eraseMarks p r) S := by
    intro e he f hf h
    obtain ⟨_, he₁, he₂⟩ := mem_filter.mp he
    obtain ⟨_, hf₁, hf₂⟩ := mem_filter.mp hf
    funext i
    by_cases hi : i = p ∨ i = r
    · rcases hi with rfl | rfl
      · exact he₁.trans hf₁.symm
      · exact he₂.trans hf₂.symm
    simpa [eraseMarks, hi] using congrFun h i
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_image hinj]
    exact le_of_eq (sum_congr rfl fun _ he =>
      pairTerm_eq k q B X T hp hr hj (mem_filter.mp he).2.1 (mem_filter.mp he).2.2)
  · intro u _ _
    exact mul_nonneg (exp_pos _).le (markPair_nonneg _ _ _ _ _ _ _ (hP p hp) (hP r hr) j)

/-- Only fibres with second exponent at least two can contribute. -/
private theorem pairTerm_sum (k q m : ℕ) (B X T : ℝ) {P : Finset ℕ} {p r : ℕ}
    (hr : r ∈ P) :
    (∑ e ∈ exponentBox P m, pairTerm k q B X T P p r e) =
    ∑ j ∈ Icc 2 m, ∑ e ∈ (exponentBox P m).filter (fun e => e p = 1 ∧ e r = j),
      pairTerm k q B X T P p r e := by
  simp only [sum_filter]
  rw [sum_comm (s := Icc 2 m)]
  refine sum_congr rfl fun e he => ?_
  by_cases hp : e p = 1
  · have hr' := (mem_exponentBox.mp he).1 r hr
    by_cases h : 2 ≤ e r
    · simp [hp, mem_Icc, h, hr']
    have hz : multiMark r (e r) = 0 := by
      rcases (show e r = 0 ∨ e r = 1 by omega) with h | h <;> simp [multiMark, h]
    simp [pairTerm, hz]
  simp [hp, pairTerm, singleMark]

/-- If the cost and log windows bound all pair sums by M, the marked sum costs at
most M times the full unmarked mass. -/
theorem markedWeight_sum_le (k q m : ℕ) (B X T : ℝ) {P : Finset ℕ}
    (hP : ∀ i ∈ P, 0 < i) {M : ℝ}
    (h : ∀ C L : ℝ, (∑ j ∈ Icc 2 m, ∑ p ∈ P, ∑ r ∈ P, markPair k q B X T C L p r j) ≤ M) :
    (∑ e ∈ exponentBox P m, markedWeight k q B X T P e) ≤
    (∏ p ∈ P, ∑ j ∈ range (m + 1), exp (-primeCost k q B p j)) * M := by
  let S := exponentBox P m
  let w (e : ℕ → ℕ) (p r j : ℕ) := exp (-vectorCost k q B P e) *
    markPair k q B X T (vectorCost k q B P e) (vectorLog P e) p r j
  have hpair (e : ℕ → ℕ) : markedWeight k q B X T P e =
      ∑ p ∈ P, ∑ r ∈ P, pairTerm k q B X T P p r e := by
    unfold markedWeight
    split <;> rename_i hb
    · simp only [pairTerm, if_pos hb, sum_mul, mul_sum]
      exact sum_comm
    · simp [pairTerm, hb]
  simp_rw [hpair]
  rw [sum_comm, ← box_weight, sum_mul]
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ Icc 2 m, ∑ e ∈ S, w e p r j := by
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      refine sum_le_sum fun r hr => ?_
      rw [pairTerm_sum k q m B X T hr]
      exact sum_le_sum fun j hj => fibre_bound k q m B X T hp hr hP (mem_Icc.mp hj).1
    _ = ∑ e ∈ S, ∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ Icc 2 m, w e p r j := by
      simp_rw [sum_comm (s := Icc 2 m) (t := S), sum_comm (s := P) (t := S)]
    _ ≤ _ := by
      refine sum_le_sum fun e _ => ?_
      simp_rw [sum_comm (s := P) (t := Icc 2 m)]
      simp only [w, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (h _ _) (exp_pos _).le

end
end Problem34
