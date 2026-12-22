module

public import Problem34.OrbitCard
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Mixing uniform laws on the disjoint pattern orbits preserves symmetry.
The entropy of the mixture has one explicit contribution for each orbit. -/

open Finset Real
open scoped Classical

namespace Problem34

/-- Give orbit `j` mass `w j`, divided equally among its members. -/
noncomputable def orbitMixture {k q : ℕ} (w : ℕ → ℝ) (c : WitnessPattern k q) : ℝ :=
  ∑ j ∈ Icc 1 q, if c ∈ patternOrbit k q j then w j / (patternOrbit k q j).card else 0

/-- The probability of an orbit member is the orbit weight divided by its size. -/
theorem orbitMixture_at {k q j : ℕ} {w : ℕ → ℝ} (hj : j ∈ Icc 1 q)
    {c : WitnessPattern k q} (hc : c ∈ patternOrbit k q j) :
    orbitMixture w c = w j / (patternOrbit k q j).card := by
  unfold orbitMixture
  rw [sum_eq_single_of_mem j hj]
  · simp [hc]
  · intro r hr hne
    have hn : c ∉ patternOrbit k q r := fun he =>
      disjoint_left.mp (patternOrbit_disjoint hr hj hne) he hc
    simp [hn]

/-- Nonnegative orbit weights give a nonnegative mixture. -/
theorem orbitMixture_nonneg {k q : ℕ} {w : ℕ → ℝ} (hw : ∀ j ∈ Icc 1 q, 0 ≤ w j)
    (c : WitnessPattern k q) : 0 ≤ orbitMixture w c := by
  unfold orbitMixture
  refine sum_nonneg fun j hj => ?_
  split_ifs <;> positivity [hw j hj]

/-- The orbit mixture is invariant under coordinate permutations. -/
theorem orbitMixture_symm {k q : ℕ} (w : ℕ → ℝ) (σ : Equiv.Perm (Fin k))
    (c : WitnessPattern k q) : orbitMixture w (patternPerm σ c) = orbitMixture w c := by
  unfold orbitMixture
  exact sum_congr rfl fun _ _ => by simp [patternOrbit_perm]

/-- The mixture has the total mass of its weights. -/
theorem orbitMixture_sum {k q : ℕ} (hqk : q ≤ k) (w : ℕ → ℝ) :
    ∑ c : WitnessPattern k q, orbitMixture w c = ∑ j ∈ Icc 1 q, w j := by
  unfold orbitMixture
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hn : ((patternOrbit k q j).card : ℝ) ≠ 0 := by
    exact_mod_cast (patternOrbit_nonempty hqk hj).card_ne_zero
  field_simp

/-- Each orbit contributes its constant point entropy, multiplied by its size. -/
theorem finiteEntropy_orbitMixture {k q : ℕ} (w : ℕ → ℝ) :
    finiteEntropy (fun c : WitnessPattern k q => orbitMixture w c) =
      ∑ j ∈ Icc 1 q, (patternOrbit k q j).card *
        negMulLog (w j / (patternOrbit k q j).card) := by
  have hpoint (c : WitnessPattern k q) : negMulLog (orbitMixture w c) =
      ∑ j ∈ Icc 1 q, if c ∈ patternOrbit k q j then negMulLog (w j / (patternOrbit k q j).card)
        else 0 := by
    by_cases h : ∃ j ∈ Icc 1 q, c ∈ patternOrbit k q j
    · obtain ⟨j, hj, hc⟩ := h
      rw [orbitMixture_at hj hc, sum_eq_single_of_mem j hj]
      · simp [hc]
      · intro r hr hne
        have hn : c ∉ patternOrbit k q r := fun he =>
          disjoint_left.mp (patternOrbit_disjoint hr hj hne) he hc
        simp [hn]
    · have hn (j : ℕ) (hj : j ∈ Icc 1 q) : c ∉ patternOrbit k q j := fun hc => h ⟨j, hj, hc⟩
      have hzero : orbitMixture w c = 0 := sum_eq_zero fun j hj => by simp [hn j hj]
      rw [hzero, negMulLog_zero]
      exact (sum_eq_zero fun j hj => by simp [hn j hj]).symm
  simp_rw [finiteEntropy, hpoint]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- The explicit binomial sizes give a lower bound on the mixture entropy. -/
theorem orbit_entropy_lower {k q : ℕ} (hqk : q ≤ k) {w : ℕ → ℝ}
    (hw : ∀ j ∈ Icc 1 q, 0 ≤ w j) :
    (∑ j ∈ Icc 1 q, w j * log ((k.choose (q / j) * (k - q / j).choose (q % j)) / w j)) ≤
      finiteEntropy (fun c : WitnessPattern k q => orbitMixture w c) := by
  rw [finiteEntropy_orbitMixture]
  refine sum_le_sum fun j hj => ?_
  let M : ℕ := k.choose (q / j) * (k - q / j).choose (q % j)
  let N := (patternOrbit k q j).card
  have hMN : M ≤ N := patternOrbit_card_lower hj
  have hM : 0 < M := by
    have hr : q / j + q % j ≤ q := by
      have := Nat.div_add_mod q j
      have := Nat.mul_le_mul_right (q / j) (mem_Icc.mp hj).1
      omega
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hN : 0 < (N : ℝ) := by exact_mod_cast (hM.trans_le hMN)
  by_cases hj₀ : w j = 0
  · simp [hj₀]
  have hwp : 0 < w j := (hw j hj).lt_of_ne (Ne.symm hj₀)
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : (M : ℝ) / w j ≤ (N : ℝ) / w j :=
    div_le_div_of_nonneg_right (by exact_mod_cast hMN) hwp.le
  rw [← Nat.cast_mul]
  change w j * log ((M : ℝ) / w j) ≤ (N : ℝ) * negMulLog (w j / N)
  calc
    _ ≤ w j * log ((N : ℝ) / w j) :=
      mul_le_mul_of_nonneg_left (log_le_log (div_pos hMp hwp) hle) hwp.le
    _ = _ := by
      rw [negMulLog, log_div hN.ne' hwp.ne', log_div hwp.ne' hN.ne']
      field_simp
      ring

end Problem34
