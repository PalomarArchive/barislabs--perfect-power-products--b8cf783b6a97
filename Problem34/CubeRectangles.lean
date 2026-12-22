module

public import Problem34.CubeSlices

@[expose] public section

/-! Rectangle and triangle counts for the squarefree pairs in a cube slice. -/

namespace Problem34

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- The squarefree-product pairs in `[1,m] × [lo+1,hi]`, indexed from zero. -/
def squarefreeStrip (m lo hi : ℕ) : Finset (ℕ × ℕ) :=
  (prefixPairs (fun u v => Squarefree (u * v)) m hi).filter fun x => lo ≤ x.2

/-- Membership in a squarefree strip imposes the four endpoint bounds and squarefreeness. -/
theorem mem_squarefreeStrip {m lo hi u v : ℕ} :
    (u, v) ∈ squarefreeStrip m lo hi ↔
      u < m ∧ lo ≤ v ∧ v < hi ∧ Squarefree ((u + 1) * (v + 1)) := by
  simp only [squarefreeStrip, mem_filter, mem_prefixPairs]
  tauto

/-- Cutting a rectangle along a horizontal line splits the count exactly. -/
private theorem squarefreeStrip_card_add {m lo hi : ℕ} (h : lo ≤ hi) :
    (squarefreeStrip m lo hi).card + (prefixPairs (fun u v => Squarefree (u * v)) m lo).card =
      (prefixPairs (fun u v => Squarefree (u * v)) m hi).card := by
  let A := prefixPairs (fun u v => Squarefree (u * v)) m hi
  have heq : A.filter (fun x => ¬ lo ≤ x.2) = prefixPairs (fun u v => Squarefree (u * v)) m lo := by
    ext ⟨u, v⟩
    simp only [A, mem_filter, mem_prefixPairs, not_le]
    exact ⟨fun ⟨⟨hu, _, hsq⟩, hlo⟩ => ⟨hu, hlo, hsq⟩,
      fun ⟨hu, hlo, hsq⟩ => ⟨⟨hu, hlo.trans_le h, hsq⟩, hlo⟩⟩
  unfold squarefreeStrip
  rw [← heq, card_filter_add_card_filter_not]

/-- Integer rounding contributes a vanishing normalised error. -/
private theorem tendsto_floor_mul_normalised {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ => (⌊c * N⌋₊ : ℝ) / N) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

/-- A rectangle between two scaled endpoints has the expected squarefree-product density. -/
theorem tendsto_squarefreeStrip {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b ≤ c) :
    Tendsto (fun N : ℕ => ((squarefreeStrip ⌊a * N⌋₊ ⌊b * N⌋₊ ⌊c * N⌋₊).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (squarefreePairDensity * a * (c - b))) := by
  have ha' := tendsto_floor_mul_normalised ha
  have hb' := tendsto_floor_mul_normalised hb
  have hc' := tendsto_floor_mul_normalised (hb.trans hbc)
  have h := (tendsto_squarefree_prefixPairs ha' hc').sub (tendsto_squarefree_prefixPairs ha' hb')
  rw [mul_sub]
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  have h := squarefreeStrip_card_add (m := ⌊a * N⌋₊) (Nat.floor_mono (by gcongr : b * N ≤ c * N))
  have hreal := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hreal
  change _ = ((squarefreeStrip ⌊a * N⌋₊ ⌊b * N⌋₊ ⌊c * N⌋₊).card : ℝ) / (N : ℝ) ^ 2
  rw [← sub_div]
  congr 1
  linarith

def squarefreeTriangle (m : ℕ) : Finset (ℕ × ℕ) :=
  prefixPairs (fun u v => Squarefree (u * v) ∧ u < v) m m

private def squarefreeDiagonal (m : ℕ) : Finset (ℕ × ℕ) :=
  prefixPairs (fun u v => Squarefree (u * v) ∧ u = v) m m

/-- Only the pair of ones can lie on the squarefree diagonal. -/
private theorem card_squarefreeDiagonal_le (m : ℕ) : (squarefreeDiagonal m).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv'
  have honly {u v : ℕ} (hxy : (u, v) ∈ squarefreeDiagonal m) : u = 0 ∧ v = 0 := by
    obtain ⟨hu, hv, hsq, heq⟩ := mem_prefixPairs.mp hxy
    have h : u + 1 = 1 := Nat.isUnit_iff.mp (hsq (u + 1) (by rw [← heq]))
    omega
  obtain ⟨rfl, rfl⟩ := honly huv
  obtain ⟨rfl, rfl⟩ := honly huv'
  rfl

/-- Swapping coordinates exchanges the two open triangles. -/
private theorem card_squarefree_square (m : ℕ) :
    (prefixPairs (fun u v => Squarefree (u * v)) m m).card =
      2 * (squarefreeTriangle m).card + (squarefreeDiagonal m).card := by
  classical
  let L := squarefreeTriangle m
  let R := prefixPairs (fun u v => Squarefree (u * v) ∧ v < u) m m
  let E := squarefreeDiagonal m
  have hswap {u v : ℕ} : (u, v) ∈ L ↔ (v, u) ∈ R := by
    simp only [L, R, squarefreeTriangle, mem_prefixPairs]
    rw [mul_comm (v + 1) (u + 1)]
    tauto
  have hc : L.card = R.card := by
    refine card_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_
    · rintro ⟨u, v⟩ h
      exact hswap.mp h
    · rintro ⟨u, v⟩ h
      exact hswap.mpr h
    · simp
    · simp
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hL hR
    exact (not_lt_of_gt (mem_prefixPairs.mp hL).2.2.2) (mem_prefixPairs.mp hR).2.2.2
  have hE : Disjoint (L ∪ R) E := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hLR hE
    have h := (mem_prefixPairs.mp hE).2.2.2
    rcases mem_union.mp hLR with hL | hR
    · exact (mem_prefixPairs.mp hL).2.2.2.ne h
    · exact (mem_prefixPairs.mp hR).2.2.2.ne h.symm
  have hset : prefixPairs (fun u v => Squarefree (u * v)) m m = L ∪ R ∪ E := by
    ext ⟨u, v⟩
    simp only [L, R, E, squarefreeTriangle, squarefreeDiagonal, mem_union, mem_prefixPairs]
    grind
  rw [hset, card_union_of_disjoint hE, card_union_of_disjoint hLR, ← hc, two_mul]

/-- At fixed positive `t`, the part with `v≤N/t` is exactly a squarefree triangle. -/
theorem cubeSlice_small_eq {N t : ℕ} (ht : 0 < t) :
    (cubeSlice N t).filter (fun x => x.2 < N / t) = squarefreeTriangle (N / t) := by
  classical
  ext ⟨u, v⟩
  simp only [mem_filter, mem_cubeSlice ht, squarefreeTriangle, mem_prefixPairs,
    Nat.add_lt_add_iff_right]
  refine ⟨fun ⟨⟨hsq, huv, hprod⟩, hv⟩ => ⟨huv.trans hv, hv, hsq, huv⟩, ?_⟩
  rintro ⟨hu, hv, hsq, huv⟩
  have h : (v + 1) * t ≤ N := (Nat.le_div_iff_mul_le ht).mp (Nat.succ_le_of_lt hv)
  refine ⟨⟨hsq, huv, ?_⟩, hv⟩
  calc
    _ ≤ (v + 1) * (v + 1) ^ 2 * t ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = (v + 1) ^ 3 * t ^ 3 := by ring
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left h _

/-- The contribution from `v≤N/t` converges to half the limiting squarefree-product square. -/
theorem tendsto_cubeSlice_small {t : ℕ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (((cubeSlice N t).filter (fun x => x.2 < N / t)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 (squarefreePairDensity / (2 * (t : ℝ) ^ 2))) := by
  have hself : Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (div_self (by exact_mod_cast hN.ne')).symm
  have hcut := tendsto_cast_nat_div_by_index ht hself
  have hs := tendsto_squarefree_prefixPairs hcut hcut
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa only [div_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2
  have hd : Tendsto (fun N : ℕ => ((squarefreeDiagonal (N / t)).card : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ => by positivity) (fun N => div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (card_squarefreeDiagonal_le (N / t))
  have hlim := (hs.sub hd).div_const (2 : ℝ)
  have harg : (squarefreePairDensity * (1 / (t : ℝ)) * (1 / (t : ℝ)) - 0) / 2 =
      squarefreePairDensity / (2 * (t : ℝ) ^ 2) := by
    have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [sub_zero]
    field_simp
  rw [harg] at hlim
  refine hlim.congr' (Filter.Eventually.of_forall fun N => ?_)
  change _ = (((cubeSlice N t).filter (fun x => x.2 < N / t)).card : ℝ) / (N : ℝ) ^ 2
  rw [cubeSlice_small_eq ht, card_squarefree_square, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end

end Problem34
