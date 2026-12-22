module

public import Problem34.ThresholdBasic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

@[expose] public section

/-! At `k = 2` the threshold is `q + 1`. For `k ≥ 3` the sign lemmas handle
`q = 1` and `2 ≤ q` with `k ≤ 3*q`. In the remaining range an equality at two
would give a small algebraic integer. The mean polynomial bounds its degree
and its conjugates, forcing the nonzero integer constant coefficient of its
minimal polynomial to have absolute value less than one. -/

open scoped BigOperators
open Set Polynomial

namespace Problem34

private noncomputable def geomPoly (q : ℕ) : ℤ[X] := ∑ j ∈ Finset.range (q + 1), X ^ j

private noncomputable def meanPoly (k q : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (q + 1), C ((k : ℤ) * j - q) * X ^ j

/-- The last geometric term determines both degree and leading coefficient. -/
private theorem geomPoly_lead (q : ℕ) : (geomPoly q).Monic ∧ (geomPoly q).natDegree = q := by
  have hd : (∑ j ∈ Finset.range q, (X : ℤ[X]) ^ j).degree < q := by
    simpa only [Fin.sum_univ_eq_sum_range, map_one, one_mul] using
      degree_sum_fin_lt (fun _ : Fin q => (1 : ℤ))
  rw [geomPoly, Finset.sum_range_succ, add_comm]
  refine ⟨monic_X_pow_add hd, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hd), natDegree_X_pow]

/-- Clearing a threshold equality gives a monic equation over the integers. -/
private theorem integral_of_poweredValue_eq {k q : ℕ} (hk : 1 < k) (hq : 0 < q) {y : ℝ}
    (h : geomSum q y ^ k = (2 : ℝ) ^ k * y ^ q) : IsIntegral ℤ (y : ℂ) := by
  let P : ℤ[X] := (geomPoly q) ^ k - C (2 ^ k) * X ^ q
  obtain ⟨hgeom, hdeg⟩ := geomPoly_lead q
  have hmonic := hgeom.pow k
  refine ⟨P, hmonic.sub_of_left ?_, ?_⟩
  · rw [degree_eq_natDegree hmonic.ne_zero, hgeom.natDegree_pow, hdeg]
    have hd : (C (2 ^ k : ℤ) * X ^ q).natDegree ≤ q :=
      (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)
    exact (degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast (by
      simpa using Nat.mul_lt_mul_of_pos_right hk hq : q < k * q))
  · have h' : (∑ j ∈ Finset.range (q + 1), (y : ℂ) ^ j) ^ k =
        (2 : ℂ) ^ k * (y : ℂ) ^ q := by exact_mod_cast h
    change aeval (y : ℂ) P = 0
    simpa only [P, geomPoly, map_sum, map_pow, aeval_X, map_sub, map_mul, aeval_C, map_ofNat,
      sub_eq_zero] using h'

/-- Evaluate the integer mean polynomial at a complex argument. -/
private theorem meanPoly_aeval (k q : ℕ) (z : ℂ) :
    aeval z (meanPoly k q) = ∑ j ∈ Finset.range (q + 1), ((k : ℂ) * j - q) * z ^ j := by
  simp [meanPoly, map_sum]

/-- The first two positive terms force the positive root below one third. -/
private theorem meanValue_small_root {k q : ℕ} (hkq : 3 * q < k) (hq : 2 ≤ q) {y : ℝ}
    (hy : 0 < y) (hmean : meanValue k q y = 0) : y < 1 / 3 := by
  by_contra! hy'
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hkq' : 3 * (q : ℝ) < k := by exact_mod_cast hkq
  have hk' : (0 : ℝ) ≤ k := by positivity
  rw [meanValue, Finset.sum_range_succ'] at hmean
  simp only [Nat.cast_zero, mul_zero, zero_sub, pow_zero, mul_one] at hmean
  push_cast at hmean
  have htail := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
    (f := fun i : ℕ => ((k : ℝ) * ((i + 1 : ℕ) : ℝ) - q) * y ^ (i + 1))
    (fun i _ _ => mul_nonneg (by push_cast; nlinarith [mul_nonneg hk' (Nat.cast_nonneg i)])
      (pow_nonneg hy.le _))
  have htail' : ((k : ℝ) - q) * y + (2 * k - q) * y ^ 2 ≤ q := by
    norm_num [Finset.sum_range_succ] at htail
    linarith
  have hfirst := mul_le_mul_of_nonneg_left hy' (show 0 ≤ (k : ℝ) - q by linarith)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hy' 2
  have hsecond := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (k : ℝ) - q by linarith)
  linarith only [htail', hfirst, hsecond, hkq', hq']

/-- Multiplication by `1 - z` makes the interior coefficients constant. -/
private theorem mul_sum_mean (k q m : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (m + 1), ((k : ℂ) * j - q) * z ^ j) * (1 - z) =
      (k : ℂ) * ((∑ j ∈ Finset.range (m + 1), z ^ j) - 1) - q -
        ((k : ℂ) * m - q) * z ^ (m + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j => z ^ j), add_mul, ih]
    push_cast
    rw [pow_succ z (m + 1)]
    ring

/-- Bound the modulus of each root of the mean polynomial. -/
private theorem norm_mean_root_le {k q : ℕ} (hk : 1 < k) (hq : 0 < q) {z : ℂ}
    (hz : aeval z (meanPoly k q) = 0) : ‖z‖ ≤ ((k : ℝ) + 1) / (k - 1) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hkpos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk'
  by_cases hn : ‖z‖ < 1
  · exact hn.le.trans ((le_div_iff₀ hkpos).2 (by linarith))
  · have hn' : 1 ≤ ‖z‖ := le_of_not_gt hn
    have hsum := mul_sum_mean k q q z
    rw [meanPoly_aeval] at hz
    rw [hz, zero_mul, Finset.sum_range_succ'] at hsum
    simp only [pow_zero, add_sub_cancel_right] at hsum
    have he : (q : ℂ) * ((k : ℂ) - 1) * z ^ (q + 1) =
        (k : ℂ) * (∑ j ∈ Finset.range q, z ^ (j + 1)) - q := by
      linear_combination hsum
    have hsumle : ‖∑ j ∈ Finset.range q, z ^ (j + 1)‖ ≤ (q : ℝ) * ‖z‖ ^ q := by
      refine le_trans (b := ∑ _ ∈ Finset.range q, ‖z‖ ^ q) ?_ (by simp)
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_pow]
      exact pow_le_pow_right₀ hn' (Finset.mem_range.mp hj)
    have hpow : 1 ≤ ‖z‖ ^ q := one_le_pow₀ hn'
    have hnormk : ‖(k : ℂ) - 1‖ = (k : ℝ) - 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos]
    have hh : (q : ℝ) * ((k : ℝ) - 1) * ‖z‖ ^ (q + 1) ≤
        (q : ℝ) * ((k : ℝ) + 1) * ‖z‖ ^ q := by
      calc
        _ = ‖(q : ℂ) * ((k : ℂ) - 1) * z ^ (q + 1)‖ := by simp [norm_pow, hnormk]
        _ ≤ (k : ℝ) * ‖∑ j ∈ Finset.range q, z ^ (j + 1)‖ + q := by
          rw [he]
          simpa only [norm_mul, Complex.norm_natCast] using
            norm_sub_le ((k : ℂ) * (∑ j ∈ Finset.range q, z ^ (j + 1))) (q : ℂ)
        _ ≤ (k : ℝ) * ((q : ℝ) * ‖z‖ ^ q) + (q : ℝ) * ‖z‖ ^ q :=
          add_le_add (mul_le_mul_of_nonneg_left hsumle (by positivity))
            (by simpa using mul_le_mul_of_nonneg_left hpow hq'.le)
        _ = _ := by ring
    apply (le_div_iff₀ hkpos).2
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (q : ℝ) * ‖z‖ ^ q)
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh

/-- Even the product of `q` copies of the modulus bound is below three. -/
private theorem norm_bound_pow_lt_three {k q : ℕ} (hkq : 3 * q < k) (hq : 0 < q) :
    (((k : ℝ) + 1) / (k - 1)) ^ q < 3 := by
  have hk : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have hkq' : (3 : ℝ) * q ≤ (k : ℝ) - 1 := by
    have h : 3 * q + 1 ≤ k := by omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast h)
  have harg : (q : ℝ) * (2 / (k - 1 : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hk]
    linarith
  calc
    _ = (2 / (k - 1 : ℝ) + 1) ^ q := by congr 1; field_simp; ring
    _ ≤ (Real.exp (2 / (k - 1))) ^ q := by
      apply pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _)
    _ = Real.exp ((q : ℝ) * (2 / (k - 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr harg
    _ < 3 := Real.exp_one_lt_three

/-- An integral root would have a nonzero integer norm of absolute value below one. -/
private theorem no_small_integral_mean_root {k q : ℕ} (hkq : 3 * q < k) (hq : 2 ≤ q)
    {y : ℝ} (hy : 0 < y) (hm : meanValue k q y = 0) (hint : IsIntegral ℤ (y : ℂ)) : False := by
  classical
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let P := minpoly ℤ (y : ℂ)
  let M : ℂ[X] := P.map (algebraMap ℤ ℂ)
  let B := ((k : ℝ) + 1) / (k - 1)
  have hq' : 0 < q := by omega
  have hk : 1 < k := by omega
  have hs : y < 1 / 3 := meanValue_small_root hkq hq hy hm
  have hb : 1 ≤ B := by
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    exact (le_div_iff₀ (sub_pos.mpr hk')).mpr (by linarith)
  have hm' : aeval (y : ℂ) (meanPoly k q) = 0 := by
    rw [meanPoly_aeval]
    simpa [meanValue] using congrArg Complex.ofReal hm
  have hdvd : P ∣ meanPoly k q := minpoly.isIntegrallyClosed_dvd hint hm'
  have hcoeff_mean : (meanPoly k q).coeff 0 ≠ 0 := by
    simp [meanPoly, coeff_zero_eq_eval_zero, eval_finsetSum, Finset.sum_range_succ', hq'.ne']
  have hcoeff : P.coeff 0 ≠ 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    exact fun h => hcoeff_mean (by simp [hQ, mul_coeff_zero, h])
  have hdeg : P.natDegree ≤ q := by
    apply (natDegree_le_of_dvd hdvd (fun h => hcoeff_mean (by simp [h]))).trans
    exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le
        (Finset.mem_range_succ_iff.mp hj))
  have hmonic : M.Monic := (minpoly.monic hint).map _
  have hsplit : M.Splits := IsAlgClosed.splits _
  have hyroot : (y : ℂ) ∈ M.roots := by
    rw [mem_roots hmonic.ne_zero, IsRoot, eval_map_algebraMap]
    exact minpoly.aeval _ _
  have hrest : (M.roots.erase (y : ℂ)).card ≤ q := by
    rw [Multiset.card_erase_of_mem hyroot, ← hsplit.natDegree_eq_card_roots,
      (minpoly.monic hint).natDegree_map]
    exact (Nat.pred_le _).trans hdeg
  have hnorm (z : ℂ) (hz : z ∈ M.roots) : ‖z‖ ≤ B := by
    rw [mem_roots hmonic.ne_zero, IsRoot, eval_map_algebraMap] at hz
    exact norm_mean_root_le hk hq' (aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz)
  have hprod : ((M.roots.erase (y : ℂ)).map norm).prod ≤ B ^ q := by
    apply (Multiset.prod_map_le_prod_map₀ norm (fun _ => B) (fun z _ => norm_nonneg z)
      (fun z hz => hnorm z (Multiset.mem_of_mem_erase hz))).trans
    simpa [Multiset.map_const', Multiset.prod_replicate] using pow_le_pow_right₀ hb hrest
  have hlt : ‖M.coeff 0‖ < 1 := by
    have hmap : ‖(M.roots.erase (y : ℂ)).prod‖ = ((M.roots.erase (y : ℂ)).map norm).prod :=
      map_multiset_prod (normHom.toMonoidHom : ℂ →* ℝ) _
    rw [hsplit.coeff_zero_eq_prod_roots_of_monic hmonic, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, ← Multiset.cons_erase hyroot, Multiset.prod_cons,
      norm_mul, hmap, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    calc
      _ ≤ y * B ^ q := mul_le_mul_of_nonneg_left hprod hy.le
      _ < y * 3 := mul_lt_mul_of_pos_left (norm_bound_pow_lt_three hkq hq') hy
      _ < (1 / 3 : ℝ) * 3 := mul_lt_mul_of_pos_right hs (by norm_num)
      _ = 1 := by norm_num
  have hge : 1 ≤ ‖M.coeff 0‖ := by
    rw [coeff_map]
    change 1 ≤ ‖(P.coeff 0 : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hcoeff
  exact hlt.not_ge hge

/-- Gap one and at least three factors are strictly below the threshold comparison. -/
theorem threshold_q_one_lt_two {k : ℕ} (hk : 3 ≤ k) : threshold k 1 < 2 := by
  apply threshold_lt_two_of_poweredSum_lt (by omega : 0 < k) (y := 1 / 2)
    (by constructor <;> norm_num)
  simpa [geomSum] using poweredSum_below_two_q_one hk

/-- The threshold is above two for gaps at least two and `k ≤ 3*q`. -/
theorem two_lt_threshold_le_three_mul {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hkq : k ≤ 3 * q) : 2 < threshold k q := by
  exact two_lt_threshold_of_lt_poweredSum hk (by omega) fun _ hy =>
    poweredSum_above_two_le_three_mul hq (by omega) hkq hy.1 hy.2

/-- Below the threshold comparison, the exponent gap is smaller than the factor count. -/
theorem gap_lt_of_threshold_lt_two {k q : ℕ} (hk : 2 ≤ k) (h : threshold k q < 2) : q < k := by
  by_contra! hq
  exact h.not_gt (two_lt_threshold_le_three_mul hk (by omega) (by omega))

/-- The unique threshold equality occurs for two factors and gap one. -/
theorem threshold_eq_two_iff {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    threshold k q = 2 ↔ k = 2 ∧ q = 1 := by
  constructor
  · intro he
    by_cases hk' : k = 2
    · subst k
      rw [threshold_two (by omega)] at he
      exact ⟨rfl, by exact_mod_cast (show (q : ℝ) = 1 by linarith)⟩
    have hk3 : 3 ≤ k := by omega
    by_cases hq' : q = 1
    · subst q
      exact ((threshold_q_one_lt_two hk3).ne he).elim
    have hq2 : 2 ≤ q := by omega
    by_cases hkq : k ≤ 3 * q
    · exact ((two_lt_threshold_le_three_mul hk hq2 hkq).ne' he).elim
    obtain ⟨y, hy, hmin, hm⟩ := exists_threshold_mean_minimizer hk (by omega : 0 < q)
    have hp := thresholdValue_pow_mul (q := q) (by omega : 0 < k) hy.1
    rw [hmin, he] at hp
    exact (no_small_integral_mean_root (lt_of_not_ge hkq) hq2 hy.1 hm
      (integral_of_poweredValue_eq (by omega) (by omega) hp.symm)).elim
  · rintro ⟨rfl, rfl⟩
    norm_num [threshold_two]

end Problem34
