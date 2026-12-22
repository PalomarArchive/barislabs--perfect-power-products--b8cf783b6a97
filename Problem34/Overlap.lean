module

public import Problem34.Decay
public import Problem34.MoveSum

@[expose] public section

/-!
# Weighted count of compatible relabellings at a fixed row

Sum first over relabellings. At a given relabelling the independent records
control the mass of compatible samples. Summing the resulting costs uses
the group estimate, leaving only a polynomial factor in the number of blocks.
-/

open Real Finset
namespace Problem34
open scoped Classical
noncomputable section

variable {k m : ℕ} {S : Type} [Fintype S]

/-- Product of the reciprocal primes in the sample. -/
def reciprocalWeight {ι : Type} [Fintype ι] (p : ι → ℕ) : ℝ :=
  sampleWeight (fun t => 1 / (t : ℝ)) p

/-- Relabellings which preserve the row and lie in the specified log window. -/
def compatibleMoves (c : S → Fin k → ℝ) (i : Fin k) (B : ℝ) (p : Fin m × S → ℕ) :=
  univ.filter fun σ : Relabelling m S =>
    (∀ x, displacement c σ x ∈ rowSpace i) ∧ logCompatible (displacement c σ) B p

/-- Count the same compatible pairs of samples and relabellings in either order. -/
private theorem switch_sum (A : Finset (Fin m × S → ℕ)) (c : S → Fin k → ℝ)
    (i : Fin k) (B : ℝ) :
    (∑ p ∈ A, reciprocalWeight p * (compatibleMoves c i B p).card) =
    ∑ σ : Relabelling m S with (∀ x, displacement c σ x ∈ rowSpace i),
      ∑ p ∈ A with logCompatible (displacement c σ) B p, reciprocalWeight p := by
  simp only [compatibleMoves, card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ x, displacement c σ x ∈ rowSpace i <;> simp [h, -Prod.forall]

omit [Fintype S] in
/-- Bound the constant cost per record and combine the exponential penalties. -/
private theorem record_penalty {R T : ℝ} (ht : 0 ≤ T)
    {I : Finset (Fin m × S)} (hi : I.card ≤ k) :
    (∏ x ∈ I, ((T + 2) * (exp 1 * log 4)) * exp (-((x.1.val + 1 : ℝ) * R))) ≤
      (1 + (T + 2) * (exp 1 * log 4)) ^ k * exp (-R * moveHeight I) := by
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [prod_mul_distrib, prod_const, ← Real.exp_sum]
  have he : (∑ x ∈ I, -((x.1.val + 1 : ℝ) * R)) = -R * moveHeight I := by
    simp only [moveHeight, Nat.cast_sum, Nat.cast_add, Nat.cast_one, mul_sum, neg_mul,
      mul_comm R]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hi)

/-- A uniform bound for the weighted number of compatible relabellings. -/
theorem compatibleMoves_bound (c : S → Fin k → ℝ) {B R D : ℝ}
    (hb : 0 ≤ B) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hs : ∀ i : Fin k, ∀ V ≤ rowSpace i, patternScore c R V ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (A : Finset (Fin m × S → ℕ)),
      (∀ p ∈ A, ∀ x : Fin m × S, Nat.Prime (p x) ∧ exp ((x.1.val + 1 : ℝ) * R) ≤ log (p x)) →
      (∀ x, ∀ p ∈ A, 1 ≤ ∑ r ∈ A with agreeOff {x} p r, 1 / (r x : ℝ)) →
      ∀ i : Fin k, (∑ p ∈ A, reciprocalWeight p * (compatibleMoves c i B p).card) ≤
        K * ((m : ℝ) * (Fintype.card S * (Fintype.card S : ℝ)) + 1) ^ k * D ^ m *
          (∑ p ∈ A, reciprocalWeight p) := by
  let F := (univ : Finset (S × S)).image fun y => c y.1 - c y.2
  obtain ⟨T, ht, hT⟩ := exists_log_diameter F hb
  let L := 1 + (T + 2) * (exp 1 * log 4)
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L ^ k * (k + 1 : ℝ), by positivity, ?_⟩
  intro m A ha hl i
  let Z := ∑ p ∈ A, reciprocalWeight p
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  choose I hi using fun σ : Relabelling m S => exists_moveRecord c σ
  let U := univ.filter fun σ : Relabelling m S => ∀ x, displacement c σ x ∈ rowSpace i
  have hsum := move_cost_sum_le c hr hd i (hs i) U I
    (fun _ h => (mem_filter.mp h).2) (fun σ _ => hi σ)
  rw [switch_sum]
  calc
    _ ≤ ∑ σ ∈ U, L ^ k * exp (-R * moveHeight (I σ)) * Z := by
      refine sum_le_sum fun σ _ => ?_
      have hv (x : Fin m × S) (_ : x ∈ I σ) : displacement c σ x ∈ F :=
        mem_image.mpr ⟨(σ x.1 x.2, x.2), mem_univ _, rfl⟩
      have hw := compatible_penalty ht A (fun x => (x.1.val + 1 : ℝ) * R) ha
        (fun x _ => hl x) (hT _ _ hv (hi σ).2.1)
      exact hw.trans (mul_le_mul_of_nonneg_right (record_penalty ht (hi σ).1) hz)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (pow_nonneg hL.le _)) hz)
      push_cast
      unfold Z
      exact le_of_eq (by ring)

end
end Problem34
