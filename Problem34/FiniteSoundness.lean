module

public import Problem34.FiniteCertificate
public import Problem34.TailParameters
public import Problem34.WitnessAssembly

@[expose] public section

/-! A passing finite certificate proves the two analytic inequalities for
the orbit mixture. Only rational arithmetic is used by the checker. -/

open Finset Real

namespace Problem34

private theorem meanValue_closed (k q : ℕ) (y : ℝ) : meanValue k q y * (1 - y) ^ 2 =
    ((k : ℝ) * y - q * (1 - y)) +
      (q * (1 - y) - k * ((q + 1 : ℝ) - q * y)) * y ^ (q + 1) := by
  have hm : meanValue k q y =
      (k : ℝ) * (∑ j ∈ range (q + 1), (j : ℝ) * y ^ j) - q * geomSum q y := by
    rw [meanValue, geomSum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hs : geomSum q y * (1 - y) = 1 - y ^ (q + 1) := geom_sum_mul_neg _ _
  rw [hm]
  calc
    _ = (k : ℝ) * ((∑ j ∈ range (q + 1), (j : ℝ) * y ^ j) * (1 - y)) * (1 - y) -
        q * (geomSum q y * (1 - y)) * (1 - y) := by ring
    _ = _ := by rw [weighted_geom_mul, hs]; linear_combination (k : ℝ) * y * hs

private theorem integerMeanSign_eq_real (k q a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    (integerMeanSign k q a b : ℝ) =
      meanValue k q ((a : ℝ) / b) * (1 - (a : ℝ) / b) ^ 2 * (b : ℝ) ^ (q + 2) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [meanValue_closed, div_pow, pow_succ (b : ℝ) (q + 1)]
  unfold integerMeanSign
  push_cast
  field_simp

private theorem meanValue_strict_of_gap_lt {k q : ℕ} (hq : 0 < q) (hqk : q < k)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : meanValue k q x < meanValue k q y := by
  simp only [meanValue, sum_range_succ', Nat.cast_zero, mul_zero, zero_sub, pow_zero, mul_one]
  apply add_lt_add_left
  apply sum_lt_sum
  · intro j _
    have hki := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.succ_pos j) (Nat.cast_nonneg (α := ℝ) k)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) ?_
    linarith [show (q : ℝ) < k by exact_mod_cast hqk]
  · refine ⟨0, mem_range.mpr hq, ?_⟩
    have hk' : (q : ℝ) < k := by exact_mod_cast hqk
    simpa using mul_lt_mul_of_pos_left hxy (sub_pos.mpr hk')

private theorem bracket_contains_root {k q a b : ℕ} (hq : 0 < q) (hqk : q < k)
    (hab : a < b) (hb : b < 1000)
    (hleft : integerMeanSign k q a 1000 < 0) (hright : 0 ≤ integerMeanSign k q b 1000)
    {y : ℝ} (hy : 0 < y) (hm : meanValue k q y = 0) :
    (a : ℝ) / 1000 ≤ y ∧ y ≤ (b : ℝ) / 1000 := by
  have has : (a : ℝ) < 1000 := by exact_mod_cast (hab.trans hb)
  have hbs : (b : ℝ) < 1000 := by exact_mod_cast hb
  have hlp : 0 < (1 - (a : ℝ) / 1000) ^ (2 : ℕ) * (1000 : ℝ) ^ (q + 2) :=
    mul_pos (pow_pos (by linarith) _) (by positivity)
  have hrp : 0 < (1 - (b : ℝ) / 1000) ^ (2 : ℕ) * (1000 : ℝ) ^ (q + 2) :=
    mul_pos (pow_pos (by linarith) _) (by positivity)
  have hl : (integerMeanSign k q a 1000 : ℝ) < 0 := by exact_mod_cast hleft
  have hr : 0 ≤ (integerMeanSign k q b 1000 : ℝ) := by exact_mod_cast hright
  rw [integerMeanSign_eq_real _ _ _ (by decide), mul_assoc] at hl hr
  have hl' : meanValue k q ((a : ℝ) / 1000) < 0 := by
    exact lt_of_mul_lt_mul_right (by simpa only [zero_mul, Nat.cast_ofNat] using hl) hlp.le
  have hr' : 0 ≤ meanValue k q ((b : ℝ) / 1000) := by
    exact le_of_mul_le_mul_right (by simpa only [zero_mul, Nat.cast_ofNat] using hr) hrp
  constructor
  · by_contra! hh
    have hmono := meanValue_mono_of_gap_le hqk.le hy.le hh.le
    rw [hm] at hmono
    exact hl'.not_ge hmono
  · by_contra! hh
    have hmono := meanValue_strict_of_gap_lt hq hqk (by positivity : 0 ≤ (b : ℝ) / 1000) hh
    rw [hm] at hmono
    exact hmono.not_ge hr'

private theorem geomSum_one_le (q : ℕ) {y : ℝ} (hy : 0 ≤ y) : 1 ≤ geomSum q y := by
  unfold geomSum
  exact (pow_zero y).ge.trans (single_le_sum (fun j _ => pow_nonneg hy j)
    (mem_range_succ_iff.mpr (Nat.zero_le q)))

private theorem high_geometric_lower {q j : ℕ} {l u : ℚ} {y : ℝ} (hl : (0 : ℝ) ≤ l)
    (hly : (l : ℝ) ≤ y) (hyu : y ≤ (u : ℝ)) (hu : (u : ℝ) < 1) (hy : 0 < y) :
    (l : ℝ) ^ j * (1 - (u : ℝ)) ≤ geometricMass q y j := by
  have hgeom : (1 - y) * geomSum q y ≤ 1 := by
    rw [mul_comm, geomSum, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hy.le _)
  have hh : 1 - (u : ℝ) ≤ 1 / geomSum q y :=
    (sub_le_sub_left hyu 1).trans ((le_div_iff₀ (geomSum_pos q hy)).mpr hgeom)
  simpa [geometricMass, div_eq_mul_inv] using
    mul_le_mul (pow_le_pow_left₀ hl hly j) hh (by linarith : 0 ≤ 1 - (u : ℝ)) (pow_nonneg hy.le j)

private theorem high_geometric_upper {q j : ℕ} {l u : ℚ} {y : ℝ} (hl : (0 : ℝ) < l)
    (hly : (l : ℝ) ≤ y) (hyu : y ≤ (u : ℝ)) :
    geometricMass q y j ≤ (u : ℝ) ^ j / geomSum (finiteOrbitCap q) (l : ℝ) := by
  have hy := hl.trans_le hly
  have hs : geomSum (finiteOrbitCap q) (l : ℝ) ≤ geomSum q y := by
    refine (sum_le_sum (fun j _ => pow_le_pow_left₀ hl.le hly j)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (min_le_left _ _)))
      (fun j _ _ => pow_nonneg hy.le j)
  exact div_le_div₀ (pow_nonneg (hy.le.trans hyu) j) (pow_le_pow_left₀ hy.le hyu j)
    (geomSum_pos _ hl) hs

private theorem finiteOrbit_bounds {k q j : ℕ} {l u : ℚ} {y : ℝ} (hj : j ∈ Icc 2 q)
    (hl : (0 : ℝ) < l) (hly : (l : ℝ) ≤ y) (hyu : y ≤ (u : ℝ)) (hu : (u : ℝ) < 1) :
    (finiteOrbitLower k q j l u : ℝ) ≤ geometricOrbitWeights k q y j ∧
    geometricOrbitWeights k q y j ≤ (finiteOrbitUpper k q j l u : ℝ) := by
  have hne : j ≠ 1 := by have := (mem_Icc.mp hj).1; omega
  have hn : 0 < (↑(q / j) : ℝ) := by
    exact_mod_cast Nat.div_pos (mem_Icc.mp hj).2 (by have := (mem_Icc.mp hj).1; omega)
  rw [geometricOrbitWeights, if_neg hne]
  simp only [finiteOrbitLower, finiteOrbitUpper, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
  constructor
  · exact div_le_div_of_nonneg_right (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_geometric_lower hl.le hly hyu hu (hl.trans_le hly))
        (by positivity)) hn.le
  · rw [← div_div]
    exact div_le_div_of_nonneg_right (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (high_geometric_upper (q := q) (j := j) hl hly hyu)
        (by positivity)) hn.le

private theorem finite_tail_bound {k q : ℕ} {u : ℚ} {y : ℝ} (hy : 0 < y)
    (hyu : y ≤ (u : ℝ)) (hu : (u : ℝ) < 1) :
    (∑ j ∈ Ioc (finiteOrbitCap q) q, geometricOrbitWeights k q y j) ≤
      (finiteOrbitTail k q u : ℝ) := by
  by_cases hq : q ≤ 12
  · simp [finiteOrbitCap, finiteOrbitTail, hq]
  have hcap : finiteOrbitCap q = 12 := min_eq_right (by omega)
  have hu' : 0 ≤ (u : ℝ) := hy.le.trans hyu
  rw [finiteOrbitTail, if_neg hq]
  push_cast
  calc
    _ ≤ ∑ j ∈ Ioc (finiteOrbitCap q) q, (k : ℝ) * (u : ℝ) ^ j := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_Ioc.mp hj
      have hdiv : (1 : ℝ) ≤ (↑(q / j) : ℝ) := by
        exact_mod_cast Nat.div_pos hj'.2 (by omega : 0 < j)
      have hmass : geometricMass q y j ≤ (u : ℝ) ^ j :=
        (div_le_self (pow_nonneg hy.le _) (geomSum_one_le _ hy.le)).trans
          (pow_le_pow_left₀ hy.le hyu j)
      rw [geometricOrbitWeights, if_neg (by omega : j ≠ 1)]
      exact (div_le_self (by unfold geometricMass; positivity [geomSum_pos q hy]) hdiv).trans
        (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ ≤ _ := by
      rw [← mul_sum, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Icc_add_one_left_eq_Ioc, ← Ico_add_one_right_eq_Icc, le_div_iff₀ (sub_pos.mpr hu),
        geom_sum_Ico_mul_neg _ (by omega)]
      exact sub_le_self _ (pow_nonneg hu' _)

private theorem finite_size_pos {k q j : ℕ} (hqk : q ≤ k) (hj : j ∈ Icc 1 q) :
    0 < finiteOrbitSize k q j := by
  unfold finiteOrbitSize
  rw [← Nat.choose_eq_fast_choose]
  have hv : q / j ≤ q := Nat.div_le_self _ _
  have hr : q / j + q % j ≤ q := by
    have := Nat.div_add_mod q j
    have := Nat.mul_le_mul_right (q / j) (mem_Icc.mp hj).1
    omega
  exact Nat.mul_pos (Nat.choose_pos (hv.trans hqk)) (Nat.choose_pos (by omega))

private theorem log_term_lower {q N : ℕ} (hN : 0 < N) {l u : ℚ} {w : ℝ}
    (hl : 0 < l) (hlw : (l : ℝ) ≤ w) (hwu : w ≤ (u : ℝ)) (hu : u ≤ 1) :
    (l : ℝ) * finiteLogLower q ((N : ℚ) / u) ≤ w * log ((N : ℝ) / w) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hw : 0 < w := hl'.trans_le hlw
  have hw1 : w ≤ 1 := hwu.trans (by exact_mod_cast hu)
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have hN'' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu' : (0 : ℚ) < u := by exact_mod_cast (hw.trans_le hwu)
  have hu'' : (0 : ℝ) < u := hw.trans_le hwu
  have hR : (1 : ℚ) ≤ (N : ℚ) / u := (one_le_div hu').mpr (hu.trans hN')
  have he := finiteLogLower_le_log q hR
  push_cast at he
  have hlog : log ((N : ℝ) / (u : ℝ)) ≤ log ((N : ℝ) / w) :=
    log_le_log (div_pos (by positivity) hu'') (div_le_div_of_nonneg_left (by positivity) hw hwu)
  exact (mul_le_mul_of_nonneg_left (he.trans hlog) hl'.le).trans
    (mul_le_mul_of_nonneg_right hlw (log_nonneg ((one_le_div hw).mpr (hw1.trans hN''))))

/-- The finite checker certifies the full entropy witness when the threshold exceeds two. -/
theorem entropyWitness_of_finiteGapCheck {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hqk : q < k)
    (hgt : 2 < threshold k q) (hcheck : finiteGapCheck k q = true) :
    ∃ P : WitnessPattern k q → ℝ, IsEntropyWitness P := by
  have hk₂ : 2 ≤ k := by omega
  have hq₀ : 0 < q := by omega
  obtain ⟨y, hy, hmin, hm⟩ := exists_threshold_mean_minimizer hk₂ hq₀
  rcases habr : finiteGapBracket k q with ⟨a, b⟩
  simp only [finiteGapCheck, habr] at hcheck
  obtain ⟨ha, hab, hb, hleft, hright, hres₀, hres₁, hwear, hcert⟩ := of_decide_eq_true hcheck
  let l : ℚ := a / 1000
  let u : ℚ := b / 1000
  have harray : ∀ j ∈ Icc 2 (finiteOrbitCap q),
      0 < finiteOrbitLower k q j l u ∧ finiteOrbitUpper k q j l u ≤ 1 := by
    exact @of_decide_eq_true _ Finset.decidableDforallFinset hwear
  obtain ⟨hly, hyu⟩ := bracket_contains_root hq₀ hqk hab hb hleft hright hy.1 hm
  have hl : (0 : ℝ) < l := by dsimp [l]; push_cast; positivity
  have hu : (u : ℝ) < 1 := by
    dsimp [u]
    push_cast
    have h : (b : ℝ) < 1000 := by exact_mod_cast hb
    linarith
  have hly' : (l : ℝ) ≤ y := by simpa [l] using hly
  have hyu' : y ≤ (u : ℝ) := by simpa [u] using hyu
  let w := geometricOrbitWeights k q y
  let cap := finiteOrbitCap q
  have hcaplo : 2 ≤ cap := le_min hq (by decide)
  have hcaphi : cap ≤ q := min_le_left _ _
  have hs (j : ℕ) (hj : j ∈ Icc 2 cap) : j ∈ Icc 2 q :=
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hcaphi⟩
  have hhigh (j : ℕ) (hj : j ∈ Icc 2 cap) := finiteOrbit_bounds (k := k) (hs j hj) hl hly' hyu' hu
  have hw1 : w 1 = 1 - ∑ j ∈ Icc 2 q, w j := by
    dsimp only [w]
    rw [geometricOrbitWeights, if_pos rfl]
    congr 1
    exact sum_congr rfl fun j hj => by
      rw [geometricOrbitWeights, if_neg (by have := (mem_Icc.mp hj).1; omega : j ≠ 1)]
  have hsplit : (∑ j ∈ Icc 2 q, w j) = (∑ j ∈ Icc 2 cap, w j) + ∑ j ∈ Ioc cap q, w j := by
    have he : Icc 2 cap ∪ Ioc cap q = Icc 2 q := by
      ext j
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hd : Disjoint (Icc 2 cap) (Ioc cap q) := disjoint_left.mpr fun j h₁ h₂ =>
      ((mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2).elim
    rw [← he, sum_union hd]
  have hresLow : (finiteResidualLower k q l u : ℝ) ≤ w 1 := by
    have hh := sum_le_sum (s := Icc 2 cap) (fun j hj => (hhigh j hj).2)
    have ht := finite_tail_bound (k := k) (q := q) hy.1 hyu' hu
    rw [hw1]
    unfold finiteResidualLower
    push_cast
    rw [hsplit]
    linarith
  have hnonneg (j : ℕ) (hj : j ∈ Icc 1 q) : 0 ≤ w j := by
    by_cases he : j = 1
    · rw [he]
      exact (show (0 : ℝ) ≤ finiteResidualLower k q l u by exact_mod_cast hres₀.le).trans hresLow
    · change 0 ≤ geometricOrbitWeights k q y j
      rw [geometricOrbitWeights, if_neg he]
      unfold geometricMass
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg hy.1.le _)
        (geomSum_pos q hy.1).le)) (Nat.cast_nonneg _)
  have hresHigh : w 1 ≤ (finiteResidualUpper k q l u : ℝ) := by
    have hh := sum_le_sum (s := Icc 2 cap) (fun j hj => (hhigh j hj).1)
    have ht : 0 ≤ ∑ j ∈ Ioc cap q, w j := by
      refine sum_nonneg fun j hj => hnonneg j ?_
      obtain ⟨hl, hh⟩ := mem_Ioc.mp hj
      exact mem_Icc.mpr ⟨by omega, hh⟩
    rw [hw1]
    unfold finiteResidualUpper
    push_cast
    rw [hsplit]
    linarith
  have hweight₁ (j : ℕ) (hj : j ∈ Icc 1 q) : w j ≤ 1 := by
    rw [← geometricOrbitWeights_sum (k := k) (show 1 ≤ q by omega) y]
    exact single_le_sum hnonneg hj
  let term (j : ℕ) := w j * log ((finiteOrbitSize k q j : ℝ) / w j)
  have hterm (j : ℕ) (hj : j ∈ Icc 1 q) : 0 ≤ term j := by
    by_cases hw : w j = 0
    · simp [term, hw]
    · have hp : 0 < w j := (hnonneg j hj).lt_of_ne (Ne.symm hw)
      have hm : (1 : ℝ) ≤ finiteOrbitSize k q j := by exact_mod_cast finite_size_pos hqk.le hj
      exact mul_nonneg hp.le (log_nonneg ((one_le_div hp).mpr ((hweight₁ j hj).trans hm)))
  have hterm₁ : (finiteResidualLower k q l u : ℝ) *
      finiteLogLower q ((finiteOrbitSize k q 1 : ℚ) / finiteResidualUpper k q l u) ≤ term 1 :=
    log_term_lower (finite_size_pos hqk.le (mem_Icc.mpr ⟨le_rfl, by omega⟩))
      hres₀ hresLow hresHigh hres₁
  have hterms : (∑ j ∈ Icc 2 cap, (finiteOrbitLower k q j l u : ℝ) *
      finiteLogLower q ((finiteOrbitSize k q j : ℚ) / finiteOrbitUpper k q j l u)) ≤
      ∑ j ∈ Icc 2 q, term j := by
    have hsub : Icc 2 q ⊆ Icc 1 q := Icc_subset_Icc (by decide) le_rfl
    refine (sum_le_sum (fun j hj => ?_)).trans (sum_le_sum_of_subset_of_nonneg hs ?_)
    · have hmem := hsub (hs j hj)
      exact log_term_lower (finite_size_pos hqk.le hmem) (harray j hj).1 (hhigh j hj).1
        (hhigh j hj).2 (harray j hj).2
    · exact fun j hj _ => hterm j (hsub hj)
  have hEntropy : (finiteEntropyLower k q l u : ℝ) ≤ ∑ j ∈ Icc 1 q, term j := by
    rw [Icc_eq_cons_Ioc (show 1 ≤ q by omega), sum_cons, ← Icc_add_one_left_eq_Ioc]
    unfold finiteEntropyLower
    push_cast
    exact add_le_add hterm₁ hterms
  have hcert' := (Rat.cast_lt (K := ℝ)).mpr hcert
  have hcert'' : (k : ℝ) / 2 - 1 + 694 / 1000 < (finiteEntropyLower k q l u : ℝ) := by
    push_cast at hcert'
    exact hcert'
  have hH : (k : ℝ) / 2 - 1 + log 2 < ∑ j ∈ Icc 1 q, term j := by
    have hh : log 2 < (694 : ℝ) / 1000 := log_two_lt_d9.trans (by norm_num)
    linarith
  refine ⟨_, entropyWitness_of_orbit_bounds hk₂ hq₀ hqk.le hy hmin hgt hnonneg ?_⟩
  simpa only [term, finiteOrbitSize, ← Nat.choose_eq_fast_choose, Nat.cast_mul] using hH

end Problem34
