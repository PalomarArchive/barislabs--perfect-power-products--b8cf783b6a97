module

public import Problem34.FiniteEntropy

@[expose] public section

/-! Add the extra exponent to a uniformly chosen coordinate. Each fixed
shift is injective on patterns and on each marginal. Averaging preserves
symmetry and cannot decrease either entropy. -/

open Finset Real
open scoped Classical

namespace Problem34

private def shiftedLabel {k q r : ℕ} (hqr : q ≤ r) (j i : Fin k) (v : Fin (q + 1)) :
    Fin (r + 1) :=
  ⟨(v : ℕ) + (if i = j then r - q else 0), by split <;> have := v.isLt <;> omega⟩

private def shiftPattern {k q r : ℕ} (hqr : q ≤ r) (j : Fin k) (c : WitnessPattern k q) :
    WitnessPattern k r := by
  refine ⟨fun i => shiftedLabel hqr j i (c.val i), ?_⟩
  simp [shiftedLabel, sum_add_distrib, c.prop, Nat.add_sub_of_le hqr]

private theorem shiftedLabel_injective {k q r : ℕ} (hqr : q ≤ r) (j i : Fin k) :
    Function.Injective (shiftedLabel hqr j i) := by
  intro a b h
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg Fin.val h)

private theorem shiftPattern_injective {k q r : ℕ} (hqr : q ≤ r) (j : Fin k) :
    Function.Injective (shiftPattern hqr j) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact shiftedLabel_injective hqr j i (congrArg (fun c : WitnessPattern k r => c.val i) h)

private theorem shiftPattern_perm {k q r : ℕ} (hqr : q ≤ r) (σ : Equiv.Perm (Fin k))
    (j : Fin k) (c : WitnessPattern k q) :
    shiftPattern hqr (σ j) (patternPerm σ c) = patternPerm σ (shiftPattern hqr j c) := by
  apply Subtype.ext
  funext i
  obtain ⟨a, rfl⟩ := σ.surjective i
  apply Fin.ext
  rw [patternPerm_apply_coord]
  change ((patternPerm σ c).val (σ a) : ℕ) + (if σ a = σ j then r - q else 0) =
    (c.val a : ℕ) + (if a = j then r - q else 0)
  simp only [patternPerm_apply_coord, σ.injective.eq_iff]

private theorem average_constant {k : ℕ} (hk : 0 < k) (c : ℝ) :
    (∑ _ : Fin k, c) / (k : ℝ) = c := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [nsmul_eq_mul, mul_comm (k : ℝ) c, hk']

private theorem entropy_average_le_of_uniform {α : Type*} [Fintype α] {k : ℕ} (hk : 0 < k)
    {P : Fin k → α → ℝ} (hP : ∀ i a, 0 ≤ P i a) {H : ℝ}
    (hH : ∀ i, finiteEntropy (P i) = H) : H ≤ finiteEntropy (averageMass P) := by
  have h := mean_finiteEntropy_le hk hP
  simpa only [hH, average_constant hk] using h

/-- Increasing the total gap preserves the existence of a symmetric entropy witness. -/
theorem entropyWitness_extend {k q r : ℕ} (hk : 0 < k) (hqr : q ≤ r)
    {P : WitnessPattern k q → ℝ} (hP : IsEntropyWitness P) :
    ∃ Q : WitnessPattern k r → ℝ, IsEntropyWitness Q := by
  obtain ⟨hP0, hsum, hsym, hjoint, hmarg⟩ := hP
  let Q (j : Fin k) := pushMass (shiftPattern hqr j) P
  have hQ0 (j : Fin k) (c : WitnessPattern k r) : 0 ≤ Q j c := pushMass_nonneg _ hP0 c
  have hQsum (j : Fin k) : (∑ c, Q j c) = 1 := (sum_pushMass _ _).trans hsum
  have hcov (σ : Equiv.Perm (Fin k)) (j : Fin k) (c : WitnessPattern k r) :
      Q (σ j) (patternPerm σ c) = Q j c := by
    have hmaps : shiftPattern hqr (σ j) ∘ patternPerm σ = patternPerm σ ∘ shiftPattern hqr j :=
      funext (shiftPattern_perm hqr σ j)
    have hsym' : P ∘ patternPerm σ = P := funext (hsym σ)
    have hpush := pushMass_precomp_equiv (patternPerm σ) (shiftPattern hqr (σ j)) P
    rw [hmaps, hsym'] at hpush
    unfold Q
    rw [← hpush]
    unfold pushMass
    refine sum_congr rfl fun a _ => ?_
    by_cases h : shiftPattern hqr j a = c <;>
      simp [Function.comp_apply, (patternPerm σ).injective.eq_iff, h]
  have hmargEq (j i : Fin k) : patternMarginal (Q j) i =
      pushMass (shiftedLabel hqr j i) (patternMarginal P i) := by
    rw [patternMarginal_eq_pushMass, patternMarginal_eq_pushMass]
    change pushMass (fun c : WitnessPattern k r => c.val i) (pushMass (shiftPattern hqr j) P) = _
    rw [pushMass_comp, pushMass_comp]
    rfl
  refine ⟨averageMass Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact div_nonneg (sum_nonneg fun j _ => hQ0 j c) (Nat.cast_nonneg k)
  · unfold averageMass
    rw [← sum_div, sum_comm]
    simpa only [hQsum] using average_constant hk (1 : ℝ)
  · intro σ c
    unfold averageMass
    rw [← Equiv.sum_comp σ (fun j => Q j (patternPerm σ c))]
    simp_rw [hcov]
  · refine hjoint.trans_le (entropy_average_le_of_uniform hk hQ0 fun j => ?_)
    exact finiteEntropy_pushMass_injective (shiftPattern_injective hqr j) P
  · intro i
    rw [patternMarginal_eq_pushMass, pushMass_averageMass]
    simp_rw [← patternMarginal_eq_pushMass]
    refine (hmarg i).trans_le (entropy_average_le_of_uniform hk ?_ ?_)
    · exact fun j a => by rw [hmargEq]; exact pushMass_nonneg _ (fun b => by
        rw [patternMarginal_eq_pushMass]; exact pushMass_nonneg _ hP0 b) a
    · intro j
      rw [hmargEq, finiteEntropy_pushMass_injective (shiftedLabel_injective hqr j i)]

end Problem34
