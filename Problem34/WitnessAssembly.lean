module

public import Problem34.OrbitMixture
public import Problem34.FiniteEntropy
public import Problem34.GeometricEntropy

@[expose] public section

/-! The high-level orbit weights match the truncated geometric marginal
on labels at least two. The total mass and mean identify labels zero and
one. What remains for this construction is a pair of real inequalities
for the orbit weights and their binomial entropy bound. -/

open Finset Real
open scoped Classical

namespace Problem34

/-- For `j ≥ 2` one orbit supplies all occurrences of label `j`. -/
noncomputable def geometricOrbitWeights (k q : ℕ) (y : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then 1 - ∑ a ∈ Icc 2 q, (k : ℝ) * geometricMass q y a / (↑(q / a) : ℝ)
  else (k : ℝ) * geometricMass q y j / (↑(q / j) : ℝ)

/-- The residual weight at one makes the orbit weights sum to one. -/
theorem geometricOrbitWeights_sum {k q : ℕ} (hq : 1 ≤ q) (y : ℝ) :
    ∑ j ∈ Icc 1 q, geometricOrbitWeights k q y j = 1 := by
  rw [Icc_eq_cons_Ioc hq, sum_cons, ← Icc_add_one_left_eq_Ioc]
  have h : ∑ j ∈ Icc 2 q, geometricOrbitWeights k q y j =
      ∑ j ∈ Icc 2 q, (k : ℝ) * geometricMass q y j / (↑(q / j) : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    exact if_neg (by have := (mem_Icc.mp hj).1; omega)
  change geometricOrbitWeights k q y 1 + (∑ j ∈ Icc 2 q, geometricOrbitWeights k q y j) = 1
  rw [h]
  simp [geometricOrbitWeights]

private theorem patternCount_eq_zero_off_label {k q j a : ℕ} (ha : 2 ≤ a) (hne : a ≠ j)
    {c : WitnessPattern k q} (hc : c ∈ patternOrbit k q j) : patternCount c a = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have he := (mem_filter.mp hi).2
  obtain h | h := (mem_patternOrbit.mp hc).1 i <;> omega

private theorem count_orbitMixture {k q a : ℕ} (hqk : q ≤ k) (ha : a ∈ Icc 2 q)
    (w : ℕ → ℝ) :
    (∑ c : WitnessPattern k q, (patternCount c a : ℝ) * orbitMixture w c) =
      (↑(q / a) : ℝ) * w a := by
  have ha' : a ∈ Icc 1 q := mem_Icc.mpr ⟨by have := (mem_Icc.mp ha).1; omega, (mem_Icc.mp ha).2⟩
  simp_rw [orbitMixture, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_eq_single_of_mem a ha']
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have he : (∑ c ∈ patternOrbit k q a,
        (patternCount c a : ℝ) * (w a / (patternOrbit k q a).card)) =
        ∑ _ ∈ patternOrbit k q a, (↑(q / a) : ℝ) * (w a / (patternOrbit k q a).card) :=
      sum_congr rfl fun c hc => by rw [(mem_patternOrbit.mp hc).2]
    rw [he, sum_const, nsmul_eq_mul]
    have hn : ((patternOrbit k q a).card : ℝ) ≠ 0 := by
      exact_mod_cast (patternOrbit_nonempty hqk ha').card_ne_zero
    field_simp
  · intro j _ hj
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact sum_eq_zero fun c hc => by
      rw [patternCount_eq_zero_off_label (mem_Icc.mp ha).1 (Ne.symm hj) hc, Nat.cast_zero, zero_mul]

private theorem marginal_sum {k q : ℕ} (P : WitnessPattern k q → ℝ) (i : Fin k) :
    ∑ a, patternMarginal P i a = ∑ c, P c := by
  rw [patternMarginal_eq_pushMass, sum_pushMass]

private theorem marginal_mean {k q : ℕ} {P : WitnessPattern k q → ℝ}
    (hP : ∀ σ c, P (patternPerm σ c) = P c) (i : Fin k) :
    (k : ℝ) * (∑ a : Fin (q + 1), ((a : ℕ) : ℝ) * patternMarginal P i a) =
      (q : ℝ) * ∑ c, P c := by
  have he (j : Fin k) : (∑ a : Fin (q + 1), ((a : ℕ) : ℝ) * patternMarginal P j a) =
      ∑ c, ((c.val j : ℕ) : ℝ) * P c := by
    simp_rw [patternMarginal, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by simp
  calc
    _ = ∑ j : Fin k, ∑ a : Fin (q + 1), ((a : ℕ) : ℝ) * patternMarginal P j a := by
      simp_rw [patternMarginal_eq_of_symm hP _ i, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_fin]
    _ = _ := by
      simp_rw [he]
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun c _ => by rw [← sum_mul, ← Nat.cast_sum, c.prop]

private theorem fin_probability_eq_of_sum_mean {q : ℕ} (hq : 0 < q)
    {P Q : Fin (q + 1) → ℝ} (hsum : (∑ j, P j) = ∑ j, Q j)
    (hmean : (∑ j : Fin (q + 1), ((j : ℕ) : ℝ) * P j) =
      ∑ j : Fin (q + 1), ((j : ℕ) : ℝ) * Q j)
    (hlarge : ∀ j : Fin (q + 1), 2 ≤ (j : ℕ) → P j = Q j) : P = Q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have htail (j : Fin r) : P j.succ.succ = Q j.succ.succ := hlarge _ (by simp [Fin.val_succ])
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, one_mul] at hsum hmean
  simp_rw [htail] at hsum hmean
  have h₁ : P (Fin.succ 0) = Q (Fin.succ 0) := by linarith
  have h₀ : P 0 = Q 0 := by linarith
  funext j
  exact Fin.cases h₀ (fun a => Fin.cases h₁ htail a) j

/-- The orbit weights matching high labels also match the entire geometric marginal. -/
theorem geometricOrbit_marginal {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ k)
    {y : ℝ} (hy : 0 < y) (hm : meanValue k q y = 0) (i : Fin k) :
    patternMarginal (orbitMixture (geometricOrbitWeights k q y)) i =
      fun j : Fin (q + 1) => geometricMass q y (j : ℕ) := by
  let w := geometricOrbitWeights k q y
  let P : WitnessPattern k q → ℝ := fun c => orbitMixture w c
  have hsum : (∑ c, P c) = 1 :=
    (orbitMixture_sum hqk w).trans (geometricOrbitWeights_sum hq y)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  apply fin_probability_eq_of_sum_mean hq
  · rw [marginal_sum, hsum, Fin.sum_univ_eq_sum_range (geometricMass q y), sum_geometricMass q hy]
  · have hP := marginal_mean (P := P) (orbitMixture_symm w) i
    rw [hsum, mul_one] at hP
    rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * geometricMass q y j),
      geometricMass_mean hk hy hm]
    exact (eq_div_iff hk').mpr (by simpa [mul_comm] using hP)
  · intro j hj
    have hj' : (j : ℕ) ∈ Icc 2 q := mem_Icc.mpr ⟨hj, Nat.le_of_lt_succ j.isLt⟩
    have h := patternMarginal_mul_count (P := P) (orbitMixture_symm w) i j
    rw [count_orbitMixture hqk hj' w] at h
    have hn : (↑(q / (j : ℕ)) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.le_of_lt_succ j.isLt) (by omega : 0 < (j : ℕ))).ne'
    have hval : w (j : ℕ) = (k : ℝ) * geometricMass q y (j : ℕ) / (↑(q / (j : ℕ)) : ℝ) :=
      if_neg (by omega)
    rw [hval, ← mul_div_assoc, mul_div_cancel_left₀ _ hn] at h
    exact mul_left_cancel₀ hk' h

/-- Orbit weight and joint entropy inequalities suffice for the full finite witness. -/
theorem entropyWitness_of_orbit_bounds {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) (hqk : q ≤ k)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hmin : thresholdValue k q y = threshold k q)
    (hgt : 2 < threshold k q)
    (hw : ∀ j ∈ Icc 1 q, 0 ≤ geometricOrbitWeights k q y j)
    (hH : let w := geometricOrbitWeights k q y
      (k : ℝ) / 2 - 1 + log 2 <
        ∑ j ∈ Icc 1 q, w j * log ((k.choose (q / j) * (k - q / j).choose (q % j)) / w j)) :
    IsEntropyWitness (fun c : WitnessPattern k q =>
      orbitMixture (geometricOrbitWeights k q y) c) := by
  let w := geometricOrbitWeights k q y
  refine ⟨orbitMixture_nonneg hw, (orbitMixture_sum hqk w).trans (geometricOrbitWeights_sum hq y),
    orbitMixture_symm w, hH.trans_le (orbit_entropy_lower hqk hw), fun i => ?_⟩
  rw [geometricOrbit_marginal (by omega) hq hqk hy.1
    (mean_eq_of_threshold_minimizer hk hq hy hmin), finiteEntropy_geometricMass hk hq hy hmin]
  exact log_lt_log (by norm_num) hgt

end Problem34
