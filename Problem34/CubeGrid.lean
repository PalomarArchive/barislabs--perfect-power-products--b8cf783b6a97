module

public import Problem34.CubeRectangles
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# Grid estimates for the large second coordinate in each cube slice

Write `x=u/N` and `y=v/N`. Above `y=1/t` the boundary is `x=1/(t³*y²)`.
Each vertical strip can be bracketed with rectangles based on its two endpoints.
-/

namespace Problem34

open Finset Filter
open scoped BigOperators Topology

noncomputable section

private def gridY (t m j : ℕ) : ℝ := (j : ℝ) / ((m : ℝ) * t)

private def gridX (t m j : ℕ) : ℝ := (m : ℝ) ^ 2 / ((j : ℝ) ^ 2 * t)

private def gridCut (t m j N : ℕ) : ℕ := ⌊gridY t m j * N⌋₊

/-- Grid heights are nonnegative. -/
private theorem gridY_nonneg (t m j : ℕ) : 0 ≤ gridY t m j := by unfold gridY; positivity

/-- Grid widths are nonnegative. -/
private theorem gridX_nonneg (t m j : ℕ) : 0 ≤ gridX t m j := by unfold gridX; positivity

/-- Grid heights increase with the index. -/
private theorem gridY_mono (t m : ℕ) : Monotone (gridY t m) := by
  intro i j h
  unfold gridY
  gcongr

/-- Rounding preserves the order of the cuts. -/
private theorem gridCut_mono (t m N : ℕ) : Monotone (fun j => gridCut t m j N) := by
  intro i j h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (gridY_mono t m h) (by positivity))

/-- The first grid cut is exactly the end of the triangular part. -/
private theorem gridCut_self {m : ℕ} (hm : 0 < m) (t N : ℕ) :
    gridCut t m m N = N / t := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold gridCut gridY
  rw [show (m : ℝ) / ((m : ℝ) * t) * N = (N : ℝ) / t by
    rw [div_mul_eq_div_div, div_self h, one_div_mul_eq_div]]
  rw [Nat.floor_div_natCast, Nat.floor_natCast]

/-- The grid endpoints lie on the cubic boundary. -/
private theorem gridX_boundary {t m j : ℕ} (ht : 0 < t) (hm : 0 < m) (hj : 0 < j) :
    gridX t m j * gridY t m j ^ 2 * (t : ℝ) ^ 3 = 1 := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  unfold gridX gridY
  field_simp

/-- The width on the remainder never exceeds the triangular cutoff. -/
private theorem gridX_le {m j : ℕ} (hj : 0 < j) (h : m ≤ j) (t : ℕ) :
    gridX t m j ≤ 1 / (t : ℝ) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [gridX, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (div_le_one (sq_pos_of_pos hj')).mpr
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2)

private def gridStrip (t m j N : ℕ) (lower : Bool) : Finset (ℕ × ℕ) :=
  squarefreeStrip ⌊gridX t m (j + lower.toNat) * N⌋₊ (gridCut t m j N) (gridCut t m (j + 1) N)

/-- Half-open strips with different indices are disjoint. -/
private theorem gridStrip_disjoint (t m N : ℕ) (lower : Bool) {I : Set ℕ} :
    Set.PairwiseDisjoint I (fun j => gridStrip t m j N lower) := by
  intro i _ j _ hne
  change Disjoint (gridStrip t m i N lower) (gridStrip t m j N lower)
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ hi hj
  obtain ⟨_, hi₁, hi₂, _⟩ := mem_squarefreeStrip.mp hi
  obtain ⟨_, hj₁, hj₂, _⟩ := mem_squarefreeStrip.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((gridCut_mono t m N (Nat.succ_le_of_lt h)).trans hj₁)) hi₂
  · exact (not_lt_of_ge ((gridCut_mono t m N (Nat.succ_le_of_lt h)).trans hi₁)) hj₂

/-- Every point between the end cuts lies in some strip. -/
private theorem exists_grid_index {t m N J v : ℕ} (hmJ : m ≤ J)
    (hv₁ : gridCut t m m N ≤ v) (hv₂ : v < gridCut t m J N) :
    ∃ j ∈ Ico m J, gridCut t m j N ≤ v ∧ v < gridCut t m (j + 1) N := by
  induction J, hmJ using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    by_cases h : v < gridCut t m k N
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h
      obtain ⟨hl, hr⟩ := mem_Ico.mp hj
      exact ⟨j, mem_Ico.mpr ⟨hl, by omega⟩, h₁, h₂⟩
    · exact ⟨k, mem_Ico.mpr ⟨hk, Nat.lt_succ_self _⟩, le_of_not_gt h, hv₂⟩

private def cubeRemainder (N t : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (cubeSlice N t).filter fun x => N / t ≤ x.2

/-- Rectangles using the right endpoint fit within the remainder. -/
private theorem grid_lower_subset {N t m j : ℕ} (ht : 0 < t) (hm : 0 < m) (hj : m ≤ j) :
    gridStrip t m j N true ⊆ cubeRemainder N t := by
  rintro ⟨u, v⟩ hmem
  obtain ⟨hu, hv₁, hv₂, hsq⟩ := mem_squarefreeStrip.mp hmem
  change u < ⌊gridX t m (j + 1) * N⌋₊ at hu
  have hcut : gridCut t m m N ≤ gridCut t m j N := gridCut_mono t m N hj
  rw [gridCut_self hm] at hcut
  have hv₀ := hcut.trans hv₁
  have hfloor : ⌊gridX t m (j + 1) * N⌋₊ ≤ N / t := by
    have hle := mul_le_mul_of_nonneg_right (gridX_le (Nat.succ_pos j) (hj.trans (Nat.le_succ j)) t)
      (show (0 : ℝ) ≤ N by positivity)
    have := Nat.floor_mono hle
    rwa [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast] at this
  have hu' : (u + 1 : ℝ) ≤ gridX t m (j + 1) * N := by
    exact_mod_cast (Nat.le_floor_iff (mul_nonneg (gridX_nonneg _ _ _) (Nat.cast_nonneg N))).mp
      (Nat.succ_le_of_lt hu)
  have hv' : (v + 1 : ℝ) ≤ gridY t m (j + 1) * N := by
    exact_mod_cast (Nat.le_floor_iff (mul_nonneg (gridY_nonneg _ _ _) (Nat.cast_nonneg N))).mp
      (Nat.succ_le_of_lt hv₂)
  have hprod : (u + 1 : ℝ) * (v + 1 : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by
    calc
      _ ≤ (gridX t m (j + 1) * N) * (gridY t m (j + 1) * N) ^ 2 * (t : ℝ) ^ 3 := by
        gcongr
        exact mul_nonneg (gridX_nonneg _ _ _) (by positivity)
      _ = (gridX t m (j + 1) * gridY t m (j + 1) ^ 2 * (t : ℝ) ^ 3) * (N : ℝ) ^ 3 := by ring
      _ = _ := by rw [gridX_boundary ht hm (Nat.succ_pos _), one_mul]
  exact mem_filter.mpr ⟨(mem_cubeSlice ht).mpr ⟨hsq, by omega, by exact_mod_cast hprod⟩, hv₀⟩

/-- Left endpoint rectangles cover the truncated remainder. -/
private theorem grid_upper_cover {N t m J : ℕ} (hN : 0 < N) (ht : 0 < t) (hm : 0 < m)
    (hmJ : m ≤ J) :
    (cubeRemainder N t).filter (fun x => x.2 < gridCut t m J N) ⊆
      (Ico m J).biUnion (fun j => gridStrip t m j N false) := by
  classical
  rintro ⟨u, v⟩ hmem
  obtain ⟨hmem, hv₂⟩ := mem_filter.mp hmem
  obtain ⟨hslice, hv₁⟩ := mem_filter.mp hmem
  rw [← gridCut_self hm] at hv₁
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_grid_index hmJ hv₁ hv₂
  obtain ⟨hsq, _, hpow⟩ := (mem_cubeSlice ht).mp hslice
  have hp : (u + 1 : ℝ) * (v + 1 : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by exact_mod_cast hpow
  have hv : gridY t m j * N ≤ (v + 1 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.lt_of_floor_lt (show ⌊gridY t m j * N⌋₊ < v + 1 from Nat.lt_succ_of_le hj₁)).le
  have hj₀ : 0 < j := hm.trans_le (mem_Ico.mp hj).1
  have hy : 0 < gridY t m j := by
    unfold gridY
    exact div_pos (by exact_mod_cast hj₀) (mul_pos (by exact_mod_cast hm) (by exact_mod_cast ht))
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hu : (u + 1 : ℝ) ≤ gridX t m j * N := by
    apply (mul_le_mul_iff_of_pos_right
      (show 0 < (gridY t m j * N) ^ 2 * (t : ℝ) ^ 3 by positivity)).mp
    calc
      _ ≤ (u + 1 : ℝ) * (v + 1 : ℝ) ^ 2 * (t : ℝ) ^ 3 := by rw [mul_assoc]; gcongr
      _ ≤ _ := hp
      _ = (gridX t m j * gridY t m j ^ 2 * (t : ℝ) ^ 3) * (N : ℝ) ^ 3 := by
        rw [gridX_boundary ht hm hj₀, one_mul]
      _ = _ := by ring
  have hfloor : u + 1 ≤ ⌊gridX t m j * N⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_add, Nat.cast_one] using hu)
  refine mem_biUnion.mpr ⟨j, hj, mem_squarefreeStrip.mpr ⟨?_, hj₁, hj₂, hsq⟩⟩
  change u < ⌊gridX t m (j + 0) * N⌋₊
  simpa only [add_zero] using Nat.lt_of_succ_le hfloor

private def gridWeight (m j : ℕ) (lower : Bool) : ℝ :=
  (m : ℝ) / ((j + lower.toNat : ℕ) : ℝ) ^ 2

/-- The limiting rectangle masses are the scaled grid weights. -/
private theorem tendsto_gridStrips {t m J : ℕ} (ht : 0 < t) (hm : 0 < m) (lower : Bool) :
    Tendsto (fun N : ℕ => ∑ j ∈ Ico m J, ((gridStrip t m j N lower).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (squarefreePairDensity / (t : ℝ) ^ 2 * ∑ j ∈ Ico m J, gridWeight m j lower)) := by
  rw [mul_sum]
  refine tendsto_finsetSum _ fun j hj => ?_
  have ha := gridX_nonneg t m (j + lower.toNat)
  have hb := gridY_nonneg t m j
  have hbc := gridY_mono t m (Nat.le_succ j)
  have hn := tendsto_squarefreeStrip ha hb hbc
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hj₀ : 0 < j + lower.toNat := hm.trans_le ((mem_Ico.mp hj).1.trans (Nat.le_add_right _ _))
  have hj' : ((j + lower.toNat : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hj₀.ne'
  have heq : squarefreePairDensity * gridX t m (j + lower.toNat) *
      (gridY t m (j + 1) - gridY t m j) =
        squarefreePairDensity / (t : ℝ) ^ 2 * gridWeight m j lower := by
    unfold gridWeight gridX gridY
    push_cast at hj' ⊢
    field_simp
    ring
  simpa only [gridStrip, gridCut, heq] using hn

/-- Telescope successive differences in decreasing order. -/
private theorem sum_Ico_telescope (f : ℕ → ℝ) {m J : ℕ} (hmJ : m ≤ J) :
    (∑ j ∈ Ico m J, (f j - f (j + 1))) = f m - f J := by
  simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -f i) hmJ

/-- A telescoping middle sum bounds both endpoint approximations. -/
private theorem gridWeight_bounds {m J : ℕ} (hm : 0 < m) (h : m ≤ J) :
    1 - (m : ℝ) / J - 1 / (m : ℝ) ≤ ∑ j ∈ Ico m J, gridWeight m j true ∧
      (∑ j ∈ Ico m J, gridWeight m j false) ≤ 1 + 1 / (m : ℝ) := by
  let g (j : ℕ) := (m : ℝ) / (j : ℝ)
  let S := Ico m J
  have hg (j : ℕ) (hj : j ∈ S) :
      gridWeight m j true ≤ g j - g (j + 1) ∧ g j - g (j + 1) ≤ gridWeight m j false := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hm.trans_le (mem_Ico.mp hj).1
    have heq : g j - g (j + 1) = (m : ℝ) / ((j : ℝ) * (j + 1)) := by
      dsimp [g]
      push_cast
      field_simp
      ring
    rw [heq]
    simp only [gridWeight, Bool.toNat_true, Bool.toNat_false, Nat.cast_add, Nat.cast_one, add_zero]
    constructor <;> exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hg₁ := sum_le_sum fun j hj => (hg j hj).1
  have hg₂ := sum_le_sum fun j hj => (hg j hj).2
  have htelescope := sum_Ico_telescope g h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : (∑ j ∈ S, gridWeight m j false) - (∑ j ∈ S, gridWeight m j true) ≤ 1 / (m : ℝ) := by
    rw [← sum_sub_distrib]
    have ht := sum_Ico_telescope (fun j => gridWeight m j false) h
    simp only [gridWeight, Bool.toNat_false, Bool.toNat_true, add_zero] at ht ⊢
    rw [ht]
    have h0 : (0 : ℝ) ≤ (m : ℝ) / (J : ℝ) ^ 2 := by positivity
    have h1 : (m : ℝ) / (m : ℝ) ^ 2 = 1 / (m : ℝ) := by field_simp
    linarith
  change ∑ j ∈ S, (g j - g (j + 1)) = g m - g J at htelescope
  rw [htelescope] at hg₁ hg₂
  dsimp [g] at hg₁ hg₂
  rw [div_self hm'] at hg₁ hg₂
  have hnonneg : (0 : ℝ) ≤ (m : ℝ) / (J : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Disjoint inner strips give a lower bound for the remainder. -/
private theorem grid_count_lower {N t m J : ℕ} (ht : 0 < t) (hm : 0 < m) :
    (∑ j ∈ Ico m J, ((gridStrip t m j N true).card : ℝ) / (N : ℝ) ^ 2) ≤
      ((cubeRemainder N t).card : ℝ) / (N : ℝ) ^ 2 := by
  classical
  have hsub : (Ico m J).biUnion (fun j => gridStrip t m j N true) ⊆ cubeRemainder N t := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    exact grid_lower_subset ht hm (mem_Ico.mp hj).1 hxj
  have h := card_le_card hsub
  rw [card_biUnion (gridStrip_disjoint t m N true)] at h
  simp_rw [div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Outer strips and a reciprocal bound control the remainder. -/
private theorem eventually_grid_count_upper {t m J : ℕ} (ht : 0 < t) (hm : 0 < m) (h : m ≤ J) :
    ∀ᶠ N : ℕ in atTop, ((cubeRemainder N t).card : ℝ) / (N : ℝ) ^ 2 ≤
      (∑ j ∈ Ico m J, ((gridStrip t m j N false).card : ℝ) / (N : ℝ) ^ 2) +
        (2 * (m : ℝ)) / ((J : ℝ) * (t : ℝ) ^ 2) := by
  classical
  have hJ : 0 < J := hm.trans_le h
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hy : 0 < gridY t m J := by unfold gridY; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / gridY t m J)
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop (0 : ℕ)] with N hN hn₀
  let B := gridCut t m J N
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn₀
  have hN' : (K : ℝ) ≤ N := by exact_mod_cast hN
  have hbig : (2 : ℝ) ≤ gridY t m J * N := by
    have := (div_le_iff₀ hy).mp (hK.le.trans hN')
    rwa [mul_comm] at this
  have hfloor : gridY t m J * N < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBr : gridY t m J * N / 2 ≤ (B : ℝ) := by linarith
  have hB : 0 < B := by
    have h : (0 : ℝ) < B := by linarith
    exact_mod_cast h
  have hsmall := card_le_card (grid_upper_cover hn₀ ht hm h)
  rw [card_biUnion (gridStrip_disjoint t m N false)] at hsmall
  have htail : (((cubeRemainder N t).filter fun x => B ≤ x.2).card : ℝ) ≤
      (N : ℝ) ^ 3 / (t : ℝ) ^ 3 / B :=
    le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _)))
      (card_cubeSlice_tail_le ht hB)
  have hpart := congrArg (fun z : ℕ => (z : ℝ))
    (card_filter_add_card_filter_not (s := cubeRemainder N t) (fun x => x.2 < B)).symm
  simp only [not_lt, Nat.cast_add] at hpart
  have htail' : (N : ℝ) ^ 3 / (t : ℝ) ^ 3 / B / (N : ℝ) ^ 2 ≤
      2 * (m : ℝ) / ((J : ℝ) * (t : ℝ) ^ 2) := by
    calc
      _ ≤ (N : ℝ) ^ 3 / (t : ℝ) ^ 3 / (gridY t m J * N / 2) / (N : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hBr
      _ = _ := by unfold gridY; field_simp
  rw [hpart, add_div]
  refine add_le_add ?_ ((div_le_div_of_nonneg_right htail (sq_nonneg _)).trans htail')
  simp_rw [div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (by positivity)

/-- A sufficiently large denominator makes a fixed quotient small. -/
private theorem exists_nat_div_lt (C ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ C / n < ε :=
  ((eventually_ge_atTop K).and ((tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat C)).2
    ε hε)).exists

/-- Refine the grid and extend its top cut to recover the remainder limit. -/
private theorem tendsto_cubeRemainder {t : ℕ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ((cubeRemainder N t).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (squarefreePairDensity / (t : ℝ) ^ 2)) := by
  let L := squarefreePairDensity / (t : ℝ) ^ 2
  have hL : 0 < L := div_pos squarefreePairDensity_pos (sq_pos_of_pos (by exact_mod_cast ht))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    have hε : 0 < (L - c) / 3 := by linarith
    obtain ⟨m, hm, hm'⟩ := exists_nat_div_lt L _ hε 1
    obtain ⟨J, hJ, hJ'⟩ := exists_nat_div_lt (L * (m : ℝ)) _ hε m
    have h := (gridWeight_bounds hm hJ).1
    have hlow : c < L * ∑ j ∈ Ico m J, gridWeight m j true := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h hL.le)
      rw [show L * (1 - (m : ℝ) / J - 1 / (m : ℝ)) = L - L * m / J - L / m by ring]
      linarith only [hm', hJ', hc]
    have hlim := tendsto_gridStrips (J := J) ht hm true
    filter_upwards [(tendsto_order.mp hlim).1 c hlow] with N hN
    exact hN.trans_le (grid_count_lower ht hm)
  · intro c hc
    have hε : 0 < (c - L) / 3 := by linarith
    obtain ⟨m, hm, hm'⟩ := exists_nat_div_lt L _ hε 1
    obtain ⟨J, hJ, hJ'⟩ := exists_nat_div_lt (2 * (m : ℝ) / (t : ℝ) ^ 2) _ hε m
    let τ := 2 * (m : ℝ) / ((J : ℝ) * (t : ℝ) ^ 2)
    have htau : τ < (c - L) / 3 := by
      dsimp only [τ]
      rw [div_mul_eq_div_div, div_right_comm]
      exact hJ'
    have h := mul_le_mul_of_nonneg_left (gridWeight_bounds hm hJ).2 hL.le
    have hupp : L * (∑ j ∈ Ico m J, gridWeight m j false) + τ < c := by
      rw [show L * (1 + 1 / (m : ℝ)) = L + L / m by ring] at h
      linarith only [h, hm', htau, hc]
    have hlim := (tendsto_gridStrips (J := J) ht hm false).add_const τ
    filter_upwards [(tendsto_order.mp hlim).2 c hupp, eventually_grid_count_upper ht hm hJ]
      with N hN hupper
    exact hupper.trans_lt hN

/-- The normalised count in a fixed cube slice is `3δ/(2t²)`, where `δ` is the box density. -/
theorem tendsto_cubeSlice {t : ℕ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ((cubeSlice N t).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (3 * squarefreePairDensity / (2 * (t : ℝ) ^ 2))) := by
  classical
  have h := (tendsto_cubeSlice_small ht).add (tendsto_cubeRemainder ht)
  have heq : squarefreePairDensity / (2 * (t : ℝ) ^ 2) + squarefreePairDensity / (t : ℝ) ^ 2 =
      3 * squarefreePairDensity / (2 * (t : ℝ) ^ 2) := by
    have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  rw [heq] at h
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  rw [← add_div]
  congr 1
  exact_mod_cast (by simpa only [cubeRemainder, not_lt] using
    (card_filter_add_card_filter_not (s := cubeSlice N t) (fun x => x.2 < N / t)))

end

end Problem34
