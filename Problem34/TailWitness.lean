module

public import Problem34.BinomialEntropy
public import Problem34.TailWeights

@[expose] public section

/-! In the large least-gap range the binomial orbit sizes alone give enough
joint entropy. The high-label orbit weight bounds reduce the estimate to
the fixed rational combination checked in TailCertificate. -/

open Finset Real

namespace Problem34

private theorem sum_tail_ranges {q : ℕ} (hq : 8 ≤ q) (f : ℕ → ℝ) :
    (∑ j ∈ Icc 1 q, f j) = f 1 + ((∑ j ∈ Icc 2 8, f j) + ∑ j ∈ Icc 9 q, f j) := by
  have hu : Icc 2 8 ∪ Icc 9 q = Icc 2 q := by
    ext j
    simp only [mem_union, mem_Icc]
    omega
  have hd : Disjoint (Icc 2 8) (Icc 9 q) := disjoint_left.mpr fun _ h₁ h₂ => by
    have := (mem_Icc.mp h₁).2
    have := (mem_Icc.mp h₂).1
    omega
  rw [Icc_eq_cons_Ioc (by omega : 1 ≤ q), sum_cons, ← Icc_add_one_left_eq_Ioc]
  change f 1 + (∑ j ∈ Icc 2 q, f j) = _
  rw [← hu, sum_union hd]

private theorem tail_binEntropy_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binEntropy a ≤ binEntropy b := by
  have h := Real.binEntropy_strictMonoOn.monotoneOn
  have he : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := by norm_num
  exact h ⟨ha, by rw [← he]; exact hab.trans hb⟩ ⟨ha.trans hab, by rwa [← he]⟩ hab

private theorem tailU_le_ratio {j : ℕ} (hj : j ∈ Icc 2 8) : (tailU j : ℝ) ≤ tailRatio := by
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by have := (mem_Icc.mp hj).1; omega)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := (mem_Icc.mp hj).1; omega)
  unfold tailU
  push_cast
  calc
    _ ≤ (tailRatio : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (by linarith [(div_le_one hj₀).mpr hj₁]) (by norm_num [tailRatio])
    _ = _ := mul_one _

/-- At a least positive gap of at least 400 the orbit mixture gives the desired witness. -/
theorem entropyWitness_of_large_minimal_gap {k q : ℕ} (hk : 3 ≤ k) (hq : 400 ≤ q)
    (hgt : 2 < threshold k q) (hmin : ∀ s, 0 < s → s < q → threshold k s ≤ 2) :
    ∃ P : WitnessPattern k q → ℝ, IsEntropyWitness P := by
  have hk' : 0 < k := by omega
  have hq' : 0 < q := by omega
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk'
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq'
  obtain ⟨_, hqk, _⟩ := minimal_positive_gap_bounds hk hq' hgt hmin
  obtain ⟨hkq, hprev⟩ := minimal_positive_gap_numeric_bounds hk hgt hmin
  have hkbig : 1356 ≤ k := by have := hprev (by omega); omega
  have hr' : (k : ℝ) / q ≤ 341 / 100 := by
    have hm : (100 : ℝ) * k < 341 * q := by exact_mod_cast hkq
    exact (div_le_div_iff₀ hq₀ (by norm_num : (0 : ℝ) < 100)).mpr (by linarith)
  obtain ⟨y, hy, hymin, hm⟩ := exists_threshold_mean_minimizer (by omega : 2 ≤ k) hq'
  obtain ⟨hr, hrhi, hylo, hyhi⟩ := minimal_gap_tail_parameters hk hq hgt hmin hy hm
  let w := geometricOrbitWeights k q y
  let v (j : ℕ) := q / j
  let B (j : ℕ) := binEntropy ((v j : ℝ) / k)
  let H := binEntropy (tailRatio : ℝ)
  let U (j : ℕ) := binEntropy (tailU j : ℝ)
  let T := ∑ j ∈ Icc 9 q, w j
  let J := ∑ j ∈ Icc 2 8, w j
  let L := ∑ j ∈ Icc 2 8, w j * U j
  have hwSum : (∑ j ∈ Icc 1 q, w j) = 1 := geometricOrbitWeights_sum (by omega) y
  have hwSplit : w 1 + (J + T) = 1 := (sum_tail_ranges (by omega) w).symm.trans hwSum
  have hJ : J ≤ ∑ j ∈ Icc 2 8, (tailB j : ℝ) :=
    sum_le_sum fun _ hj => tail_orbitWeight_le hk' hq hj (by simpa [tailRatio] using hr.le)
      hylo.le hyhi.le
  have hT : T ≤ (tailRest : ℝ) := tail_orbitWeights_sum_le hq hr' hylo.le hyhi.le
  have hTotal : J + T ≤ (tailTotal : ℝ) := by
    unfold tailTotal
    push_cast
    linarith
  have hw₁ : 0 ≤ w 1 := by linarith [hTotal.trans_lt tailTotal_lt]
  have hwn (j : ℕ) (hj : j ∈ Icc 1 q) : 0 ≤ w j := by
    by_cases he : j = 1
    · rw [he]; exact hw₁
    · have hP : 0 ≤ geometricMass q y j := div_nonneg (pow_nonneg hy.1.le _) (geomSum_pos q hy.1).le
      change 0 ≤ geometricOrbitWeights k q y j
      rw [geometricOrbitWeights, if_neg he]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) (Nat.cast_nonneg _)
  have hwle (j : ℕ) (hj : j ∈ Icc 1 q) : w j ≤ 1 :=
    (single_le_sum hwn hj).trans_eq hwSum
  have hvl (j : ℕ) : 0 ≤ (v j : ℝ) / k := by positivity
  have hvu (j : ℕ) : (v j : ℝ) / k ≤ 1 / 2 := by
    have hh : (v j : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q j
    exact (div_le_div_of_nonneg_right hh hk₀.le).trans (by linarith)
  have hB (j : ℕ) : 0 ≤ B j := binEntropy_nonneg (hvl j) ((hvu j).trans (by norm_num))
  have hH : 0 ≤ H := binEntropy_nonneg (by norm_num [tailRatio]) (by norm_num [tailRatio])
  have hB₁ : H ≤ B 1 := by
    apply tail_binEntropy_mono (by norm_num [tailRatio]) ?_ (hvu 1)
    simpa [v, tailRatio] using hr.le
  have hBU (j : ℕ) (hj : j ∈ Icc 2 8) : U j ≤ B j :=
    tail_binEntropy_mono (tail_parameters_real hj).1.le
      (tail_multiplicity_lower hk' hq hj (by simpa [tailRatio] using hr.le)) (hvu j)
  have hUH (j : ℕ) (hj : j ∈ Icc 2 8) : U j ≤ H :=
    tail_binEntropy_mono (tail_parameters_real hj).1.le (tailU_le_ratio hj)
      (by norm_num [tailRatio])
  let S := ∑ j ∈ Icc 1 q, w j * B j
  have hSlo : w 1 * H + L ≤ S := by
    unfold S
    rw [sum_tail_ranges (by omega)]
    apply add_le_add (mul_le_mul_of_nonneg_left hB₁ hw₁)
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hBU j hj) (hwn j ?_)).trans ?_
    · exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2.trans (by omega)⟩
    · exact le_add_of_nonneg_right (sum_nonneg fun j hj => mul_nonneg
        (hwn j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)) (hB j))
  have hcost : (∑ j ∈ Icc 2 8, w j * (H - U j)) ≤
      ∑ j ∈ Icc 2 8, (tailB j : ℝ) * (H - U j) :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (tail_orbitWeight_le hk' hq hj (by simpa [tailRatio] using hr.le) hylo.le hyhi.le)
      (sub_nonneg.mpr (hUH j hj))
  have hterm : (∑ j ∈ Icc 2 8, w j * (H - U j)) = J * H - L := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, J, L]
  rw [hterm] at hcost
  have hTailCost := mul_le_mul_of_nonneg_right hT hH
  have hh : (510 / 1000 : ℝ) < S := by
    refine tailEntropy_gt.trans_le ?_
    change (1 - (tailTotal : ℝ)) * H + ∑ j ∈ Icc 2 8, (tailB j : ℝ) * U j ≤ S
    have hReal : (tailTotal : ℝ) = (tailRest : ℝ) + ∑ j ∈ Icc 2 8, (tailB j : ℝ) := by
      unfold tailTotal
      push_cast
      rfl
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at hcost
    rw [hReal]
    nlinarith only [hSlo, hcost, hTailCost, congrArg (fun x : ℝ => x * H) hwSplit]
  let size (j : ℕ) : ℕ := k.choose (v j) * (k - v j).choose (q % j)
  let term (j : ℕ) := w j * log ((size j : ℝ) / w j)
  have htermLower (j : ℕ) (hj : j ∈ Icc 1 q) :
      w j * ((k : ℝ) * B j - log ((k : ℝ) + 1)) ≤ term j := by
    by_cases h₀ : w j = 0
    · simp [term, h₀]
    have hw : 0 < w j := (hwn j hj).lt_of_ne (Ne.symm h₀)
    have hv : 0 < v j := Nat.div_pos (mem_Icc.mp hj).2 (mem_Icc.mp hj).1
    have hv' : v j < k := (Nat.div_le_self q j).trans_lt hqk
    have hr₀ : v j + q % j ≤ q := by
      have he := Nat.div_add_mod q j
      have hl := Nat.mul_le_mul_right (q / j) (mem_Icc.mp hj).1
      dsimp [v]
      omega
    have hchoose : 0 < k.choose (v j) := Nat.choose_pos hv'.le
    have hsize : k.choose (v j) ≤ size j := by
      have hh := Nat.mul_le_mul_left (k.choose (v j))
        (show 1 ≤ (k - v j).choose (q % j) from Nat.choose_pos (by omega))
      simpa [size] using hh
    have hsize' : (0 : ℝ) < size j := by exact_mod_cast hchoose.trans_le hsize
    have hsz : (size j : ℝ) ≤ (size j : ℝ) / w j :=
      (le_div_iff₀ hw).mpr (by simpa using mul_le_mul_of_nonneg_left (hwle j hj) hsize'.le)
    refine mul_le_mul_of_nonneg_left (le_trans (binEntropy_choose_lower hv hv') ?_) hw.le
    exact log_le_log (by exact_mod_cast hchoose) ((by exact_mod_cast hsize :
      (k.choose (v j) : ℝ) ≤ size j).trans hsz)
  have hbound : (k : ℝ) * S - log ((k : ℝ) + 1) ≤ ∑ j ∈ Icc 1 q, term j := by
    have hsum : (∑ j ∈ Icc 1 q, w j * ((k : ℝ) * B j - log ((k : ℝ) + 1))) =
        (k : ℝ) * S - log ((k : ℝ) + 1) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hwSum, one_mul, S]
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [← hsum]
    exact sum_le_sum htermLower
  have hcorr := (div_le_iff₀ hk₀).mp (log_succ_div_le_of_1356_le hkbig)
  have hsmall : (k : ℝ) / 2 - 1 + log 2 < ∑ j ∈ Icc 1 q, term j := by
    have hg := mul_lt_mul_of_pos_left hh hk₀
    have hl : log 2 < 1 := log_two_lt_d9.trans (by norm_num)
    linarith
  refine ⟨_, entropyWitness_of_orbit_bounds (by omega) hq' hqk.le hy hymin hgt hwn ?_⟩
  simpa only [term, size, v, Nat.cast_mul] using hsmall

end Problem34
