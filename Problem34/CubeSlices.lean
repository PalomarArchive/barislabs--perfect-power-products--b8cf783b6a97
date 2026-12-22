module

public import Problem34.CubeCoordinates
public import Problem34.SquarefreeBoxes
public import Problem34.DiagonalTransfer

@[expose] public section

/-! Split the exact cube deletion formula by the common cube factor. -/

namespace Problem34

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- The squarefree pairs `u<v` with `u*v²*t³≤N³`, indexed from zero. -/
def cubeSlice (N t : ℕ) : Finset (ℕ × ℕ) :=
  prefixPairs (fun u v => Squarefree (u * v) ∧ u < v ∧ u * v ^ 2 * t ^ 3 ≤ N ^ 3) N (N ^ 3)

/-- Ordering the coordinates bounds the smaller one after restoring the cube factor. -/
private theorem mul_le_cubeRoot_of_valid {N t u v : ℕ} (huv : u ≤ v)
    (h : u * v ^ 2 * t ^ 3 ≤ N ^ 3) : u * t ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, pow_succ']
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv _))).trans h

/-- A positive cube factor makes the finite cutoffs in the slice automatic. -/
theorem mem_cubeSlice {N t u v : ℕ} (ht : 0 < t) :
    (u, v) ∈ cubeSlice N t ↔
      Squarefree ((u + 1) * (v + 1)) ∧ u < v ∧ (u + 1) * (v + 1) ^ 2 * t ^ 3 ≤ N ^ 3 := by
  simp only [cubeSlice, mem_prefixPairs, Nat.add_lt_add_iff_right]
  refine ⟨fun h => h.2.2, ?_⟩
  rintro ⟨hsq, huv, ha⟩
  have hU := mul_le_cubeRoot_of_valid (show u + 1 ≤ v + 1 by omega) ha
  have hmul := Nat.le_mul_of_pos_right (u + 1) ht
  have hV : v + 1 ≤ N ^ 3 := by
    apply le_trans _ ha
    have h : v + 1 ∣ (u + 1) * (v + 1) ^ 2 * t ^ 3 := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
    exact Nat.le_of_dvd
      (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (pow_pos ht _)) h
  exact ⟨by omega, by omega, hsq, huv, ha⟩

/-- There are no triples with cube factor greater than the endpoint's cube root. -/
theorem cubeSlice_empty_of_lt {N t : ℕ} (ht : N < t) : cubeSlice N t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨u, v⟩ hmem
  obtain ⟨_, huv, h⟩ := (mem_cubeSlice (show 0 < t by omega)).mp hmem
  have hn := mul_le_cubeRoot_of_valid (show u + 1 ≤ v + 1 by omega) h
  exact ht.not_ge ((Nat.le_mul_of_pos_left t (Nat.succ_pos u)).trans hn)

private def tagCubeSlice (t : ℕ) : (ℕ × ℕ) ↪ ℕ × ℕ × ℕ :=
  ⟨fun x => (x.1 + 1, x.2 + 1, t), by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp_all⟩

/-- The exact larger cube-kernel count is the sum of the slice counts for `1≤t≤N`. -/
theorem card_cubeTriples_pow (N : ℕ) :
    (cubeTriples (N ^ 3)).card = ∑ t ∈ Icc 1 N, (cubeSlice N t).card := by
  classical
  let A (t : ℕ) := (cubeSlice N t).map (tagCubeSlice t)
  have hset : cubeTriples (N ^ 3) = (Icc 1 N).biUnion A := by
    ext ⟨u, v, t⟩
    constructor
    · intro hmem
      obtain ⟨hsq, huv, ht, h⟩ := mem_cubeTriples.mp hmem
      have hu := Nat.pos_of_ne_zero (left_ne_zero_of_mul hsq.ne_zero)
      have hv := Nat.pos_of_ne_zero (right_ne_zero_of_mul hsq.ne_zero)
      have hnt := mul_le_cubeRoot_of_valid huv.le h
      have hmul := Nat.le_mul_of_pos_left t hu
      refine mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht, hmul.trans hnt⟩, ?_⟩
      refine mem_map.mpr ⟨(u - 1, v - 1), (mem_cubeSlice ht).mpr ?_, ?_⟩
      · simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv]
        exact ⟨hsq, by omega, h⟩
      · change (u - 1 + 1, v - 1 + 1, t) = (u, v, t)
        rw [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv]
    · intro hmem
      obtain ⟨t', ht', hA⟩ := mem_biUnion.mp hmem
      obtain ⟨⟨i, j⟩, hij, heq⟩ := mem_map.mp hA
      change (i + 1, j + 1, t') = (u, v, t) at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have ht := (mem_Icc.mp ht').1
      obtain ⟨hsq, hij', hs⟩ := (mem_cubeSlice ht).mp hij
      exact mem_cubeTriples.mpr ⟨hsq, by omega, ht, hs⟩
  have hdisj : ((Icc 1 N : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro t ht t' ht' hne
    change Disjoint (A t) (A t')
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, heq⟩ := mem_map.mp hx'
    exact hne (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) heq).symm
  rw [hset, card_biUnion hdisj]
  simp [A]

/-- The cube class below `N³` has cardinality `N`. -/
theorem card_cubeClass_pow (N : ℕ) : (cubeClass (N ^ 3)).card = N := by
  have hcard : (Icc 1 N : Finset ℕ).card = N := by simp
  refine Eq.trans ?_ hcard
  symm
  refine card_bij (fun t _ => t ^ 3) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht₀, ht₁⟩ := mem_Icc.mp ht
    have hp := Nat.pow_pos ht₀ (n := 3)
    exact mem_cubeClass.mpr ⟨mem_Icc.mpr ⟨hp, Nat.pow_le_pow_left ht₁ _⟩,
      (exists_pow_iff_powerKernel_eq_one (by decide) hp.ne').mp ⟨t, rfl⟩⟩
  · intro x _ y _ h
    exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) h
  · intro a ha
    obtain ⟨hmem, hK⟩ := mem_cubeClass.mp ha
    obtain ⟨ha₁, haₙ⟩ := mem_Icc.mp hmem
    obtain ⟨t, rfl⟩ := (exists_pow_iff_powerKernel_eq_one (by decide) (by omega)).mpr hK
    have ht₀ : 1 ≤ t := (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
      (by simpa using ha₁)
    exact ⟨t, mem_Icc.mpr ⟨ht₀, (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp haₙ⟩, rfl⟩

/-- The large-second-coordinate part admits a reciprocal-square bound. -/
theorem card_cubeSlice_tail_le {N t B : ℕ} (ht : 0 < t) (hB : 0 < B) :
    (((cubeSlice N t).filter fun x => B ≤ x.2).card : ℝ) ≤
      (N : ℝ) ^ 3 / (t : ℝ) ^ 3 / B := by
  classical
  let W := Ico (B + 1) (N ^ 3 + 1)
  let F (v : ℕ) := range (N ^ 3 / (v ^ 2 * t ^ 3)) ×ˢ {v - 1}
  have hsub : (cubeSlice N t).filter (fun x => B ≤ x.2) ⊆ W.biUnion F := by
    rintro ⟨u, v⟩ hmem
    obtain ⟨hmem, htail⟩ := mem_filter.mp hmem
    obtain ⟨_, hv, _, _, hprod⟩ := mem_prefixPairs.mp hmem
    have hd : 0 < (v + 1) ^ 2 * t ^ 3 := by positivity
    have hq : u + 1 ≤ N ^ 3 / ((v + 1) ^ 2 * t ^ 3) :=
      (Nat.le_div_iff_mul_le hd).mpr (by rwa [← mul_assoc])
    exact mem_biUnion.mpr ⟨v + 1, mem_Ico.mpr ⟨by omega, by omega⟩,
      mem_product.mpr ⟨mem_range.mpr (by omega), by simp⟩⟩
  have hle : (((cubeSlice N t).filter fun x => B ≤ x.2).card : ℝ) ≤
      ∑ v ∈ W, ((F v).card : ℝ) := by exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ v ∈ W, ((F v).card : ℝ) := hle
    _ ≤ ∑ v ∈ W, ((N : ℝ) ^ 3 / (t : ℝ) ^ 3) * (1 / (v : ℝ) ^ 2) := sum_le_sum fun v hv => by
      have hv₀ : 0 < v := by
        have := (mem_Ico.mp hv).1
        omega
      have hdiv : ((N ^ 3 / (v ^ 2 * t ^ 3) : ℕ) : ℝ) ≤
          (N : ℝ) ^ 3 / ((v : ℝ) ^ 2 * (t : ℝ) ^ 3) :=
        (le_div_iff₀ (by positivity)).mpr (by
          exact_mod_cast (Nat.div_mul_le_self (N ^ 3) (v ^ 2 * t ^ 3)))
      simp only [F, card_product, card_range, card_singleton, mul_one]
      refine hdiv.trans_eq ?_
      rw [mul_comm ((v : ℝ) ^ 2), div_mul_eq_div_div, mul_one_div]
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div ((N : ℝ) ^ 3 / (t : ℝ) ^ 3)]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le hB) (by positivity)

/-- The normalised slice sizes are dominated by the summable sequence `3/t²`. -/
theorem card_cubeSlice_div_sq_le {N t : ℕ} (ht : 0 < t) :
    ((cubeSlice N t).card : ℝ) / (N : ℝ) ^ 2 ≤ 3 / (t : ℝ) ^ 2 := by
  classical
  by_cases htN : N < t
  · rw [cubeSlice_empty_of_lt htN]
    simp
    positivity
  have htN' : t ≤ N := le_of_not_gt htN
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hN : (0 : ℝ) < N := by exact_mod_cast ht.trans_le htN'
  let B := N / t
  have hB : 0 < B := (Nat.le_div_iff_mul_le ht).mpr (by simpa using htN')
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hB_upper : (B : ℝ) ≤ (N : ℝ) / t := (le_div_iff₀ ht').mpr (by
    exact_mod_cast (Nat.div_mul_le_self N t))
  have hB_lower : (N : ℝ) / (2 * t) ≤ B := by
    have hlt : N < (B + 1) * t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self B)
    have hlt' : (N : ℝ) < ((B : ℝ) + 1) * t := by exact_mod_cast hlt
    have hb1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hlt', mul_nonneg ht'.le (sub_nonneg.mpr hb1)]
  have hsmall : (((cubeSlice N t).filter (fun x => x.2 < B)).card : ℝ) ≤ (B : ℝ) ^ 2 := by
    have hsub : (cubeSlice N t).filter (fun x => x.2 < B) ⊆ (range B) ×ˢ (range B) := by
      rintro ⟨u, v⟩ hmem
      obtain ⟨h, hv⟩ := mem_filter.mp hmem
      have hu := ((mem_cubeSlice ht).mp h).2.1.trans hv
      exact mem_product.mpr ⟨mem_range.mpr hu, mem_range.mpr hv⟩
    have h := card_le_card hsub
    rw [card_product, card_range, ← sq] at h
    exact_mod_cast h
  have hpart := congrArg (fun z : ℕ => (z : ℝ))
    (card_filter_add_card_filter_not (s := cubeSlice N t) (fun x => x.2 < B)).symm
  simp only [not_lt, Nat.cast_add] at hpart
  have hbound : ((cubeSlice N t).card : ℝ) ≤ 3 * (N : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    calc
      _ ≤ (B : ℝ) ^ 2 + (N : ℝ) ^ 3 / (t : ℝ) ^ 3 / B := by
        rw [hpart]
        exact add_le_add hsmall (card_cubeSlice_tail_le ht hB)
      _ ≤ ((N : ℝ) / t) ^ 2 + (N : ℝ) ^ 3 / (t : ℝ) ^ 3 / ((N : ℝ) / (2 * t)) :=
        add_le_add (pow_le_pow_left₀ hBr.le hB_upper 2)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hB_lower)
      _ = _ := by field_simp; ring
  exact (div_le_iff₀ (sq_pos_of_pos hN)).mpr (by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound)

end

end Problem34
