module

public import Problem34.EntropyWitness

@[expose] public section

/-! The orbit with label `j` has `⌊q/j⌋` entries equal to `j` and every
other entry is zero or one. Its total is `q`. Distinct positive labels up to
`q` have disjoint orbits, since the label is the largest entry. -/

open Finset
open scoped Classical

namespace Problem34

/-- The number of coordinates carrying the indicated label. -/
def patternCount {k q : ℕ} (c : WitnessPattern k q) (j : ℕ) : ℕ :=
  (univ.filter fun i : Fin k => (c.val i : ℕ) = j).card

/-- The patterns with a fixed positive label and the stated multiplicity. -/
noncomputable def patternOrbit (k q j : ℕ) : Finset (WitnessPattern k q) :=
  univ.filter fun c => (∀ i, (c.val i : ℕ) ≤ 1 ∨ (c.val i : ℕ) = j) ∧
    patternCount c j = q / j

/-- Membership of an orbit is exactly its coordinate and multiplicity conditions. -/
theorem mem_patternOrbit {k q j : ℕ} {c : WitnessPattern k q} : c ∈ patternOrbit k q j ↔
    (∀ i, (c.val i : ℕ) ≤ 1 ∨ (c.val i : ℕ) = j) ∧ patternCount c j = q / j := by
  simp [patternOrbit]

/-- Coordinate permutations preserve every label multiplicity. -/
theorem patternCount_perm {k q : ℕ} (σ : Equiv.Perm (Fin k)) (c : WitnessPattern k q) (j : ℕ) :
    patternCount (patternPerm σ c) j = patternCount c j := by
  simp only [patternCount, card_eq_sum_ones, sum_filter]
  rw [← Equiv.sum_comp σ (fun i => if ((patternPerm σ c).val i : ℕ) = j then (1 : ℕ) else 0)]
  simp only [patternPerm_apply_coord]

/-- The orbit of a pattern is invariant under coordinate permutations. -/
theorem patternOrbit_perm {k q j : ℕ} (σ : Equiv.Perm (Fin k)) (c : WitnessPattern k q) :
    patternPerm σ c ∈ patternOrbit k q j ↔ c ∈ patternOrbit k q j := by
  simp only [mem_patternOrbit, patternCount_perm]
  refine and_congr_left' ?_
  constructor
  · intro h i
    simpa only [patternPerm_apply_coord] using h (σ i)
  · intro h i
    obtain ⟨a, rfl⟩ := σ.surjective i
    simpa only [patternPerm_apply_coord] using h a

private theorem not_mem_larger_orbit {k q j l : ℕ} (hj : 0 < j) (hjl : j < l) (hl : l ≤ q)
    {c : WitnessPattern k q} (hc : c ∈ patternOrbit k q j) : c ∉ patternOrbit k q l := by
  intro hc'
  have hl' : 0 < l := hj.trans hjl
  have hn : 0 < patternCount c l := by
    rw [(mem_patternOrbit.mp hc').2]
    exact Nat.div_pos hl hl'
  change 0 < (univ.filter fun i : Fin k => (c.val i : ℕ) = l).card at hn
  obtain ⟨i, hi⟩ := card_pos.mp hn
  have he := (mem_filter.mp hi).2
  obtain h | h := (mem_patternOrbit.mp hc).1 i <;> omega

/-- Distinct feasible positive labels give disjoint pattern orbits. -/
theorem patternOrbit_disjoint {k q j l : ℕ} (hj : j ∈ Icc 1 q) (hl : l ∈ Icc 1 q)
    (hne : j ≠ l) : Disjoint (patternOrbit k q j) (patternOrbit k q l) := by
  rw [disjoint_left]
  intro c hc hc'
  rcases lt_or_gt_of_ne hne with h | h
  · exact not_mem_larger_orbit (mem_Icc.mp hj).1 h (mem_Icc.mp hl).2 hc hc'
  · exact not_mem_larger_orbit (mem_Icc.mp hl).1 h (mem_Icc.mp hj).2 hc' hc

/-- All coordinate marginals agree for a symmetric distribution. -/
theorem patternMarginal_eq_of_symm {k q : ℕ} {P : WitnessPattern k q → ℝ}
    (hP : ∀ σ c, P (patternPerm σ c) = P c) (i j : Fin k) :
    patternMarginal P i = patternMarginal P j := by
  funext a
  let σ := Equiv.swap i j
  have he (c : WitnessPattern k q) : (patternPerm σ c).val j = c.val i := by
    simpa only [σ, Equiv.swap_apply_left] using patternPerm_apply_coord σ c i
  unfold patternMarginal
  rw [← Equiv.sum_comp (patternPerm σ) (fun c => if c.val j = a then P c else 0)]
  simp only [he, hP]

/-- Symmetry expresses any marginal mass as the mean coordinate multiplicity divided by `k`. -/
theorem patternMarginal_mul_count {k q : ℕ} {P : WitnessPattern k q → ℝ}
    (hP : ∀ σ c, P (patternPerm σ c) = P c) (i : Fin k) (a : Fin (q + 1)) :
    (k : ℝ) * patternMarginal P i a = ∑ c, (patternCount c (a : ℕ) : ℝ) * P c := by
  calc
    _ = ∑ j : Fin k, patternMarginal P j a := by
      simp only [patternMarginal_eq_of_symm hP _ i, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ = _ := by
      unfold patternMarginal
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, patternCount]
      have he : (univ.filter fun j : Fin k => c.val j = a) =
          (univ.filter fun j : Fin k => (c.val j : ℕ) = (a : ℕ)) := by
        ext j
        simp [Fin.ext_iff]
      rw [he]

end Problem34
