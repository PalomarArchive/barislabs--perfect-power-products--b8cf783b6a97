module

public import Problem34.Threshold
public import Problem34.EulerBound
public import Problem34.Weighted
public import Problem34.PairMass
public import Problem34.DiagonalTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The Euler and marked sums give decay along the perfect powers when the
threshold is below two. Monotonicity transfers the limit to all indices. -/

open Finset Filter Real
open scoped Topology

namespace Problem34

/-- The logarithmic width eventually satisfies the finite band condition. -/
private theorem eventually_upper_band (d : ℕ) :
    ∀ᶠ X : ℝ in atTop, 8 * (d : ℝ) * (3 * log X) ≤ X := by
  have h := (isLittleO_log_id_atTop.const_mul_left (24 * (d : ℝ))).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with X hX hx
  calc
    _ = (24 * (d : ℝ)) * log X := by ring
    _ ≤ ‖(24 * (d : ℝ)) * log X‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ X := by simpa [Real.norm_eq_abs, abs_of_nonneg hx, id] using hX

/-- Any positive power absorbs the squared logarithmic window. -/
private theorem upper_bracket_le {X δ M : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hM : 0 ≤ M) :
    X ^ (2 : ℕ) * exp (-(3 * log X)) + 64 * (M * (3 * log X + 1) ^ (2 : ℕ)) ≤
      (1 + 64 * M * (3 / δ + 1) ^ (2 : ℕ)) * X ^ (2 * δ) := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hr : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ.le
  have hpow : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX (by positivity)
  have hlog : 0 ≤ log X := log_nonneg hX
  have hT : 3 * log X + 1 ≤ (3 / δ + 1) * X ^ δ := by
    exact (add_le_add (mul_le_mul_of_nonneg_left (log_le_rpow_div hx.le hδ)
      (by norm_num : (0 : ℝ) ≤ 3)) hr).trans_eq (by ring)
  have hsquare : (3 * log X + 1) ^ (2 : ℕ) ≤ (3 / δ + 1) ^ (2 : ℕ) * X ^ (2 * δ) := by
    have hp := pow_le_pow_left₀ (show 0 ≤ 3 * log X + 1 by positivity) hT 2
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, mul_comm δ] at hp
    simpa using hp
  have hfirst : X ^ (2 : ℕ) * exp (-(3 * log X)) ≤ 1 := by
    rw [exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hx,
      ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hX (by norm_num))
  calc
    _ ≤ X ^ (2 * δ) + 64 * (M * ((3 / δ + 1) ^ (2 : ℕ) * X ^ (2 * δ))) :=
      add_le_add (hfirst.trans hpow)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsquare hM) (by norm_num))
    _ = _ := by ring

/-- Below the threshold, both deletion counts are negligible at the proposed scale. -/
theorem tendsto_deletionCount_zero_of_threshold_lt (kind : TupleKind) {k q : ℕ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hthreshold : threshold k q < 2) :
    Tendsto (fun n : ℕ => (deletionCount kind k (k + q) n (by omega) : ℝ) /
      (n : ℝ) ^ ((k : ℝ) / (k + q : ℕ))) atTop (𝓝 0) := by
  have hk' : 0 < k := by omega
  have hq' : 0 < q := by omega
  have hqk : q < k := gap_lt_of_threshold_lt_two hk hthreshold
  let d := k + q
  have hd : d ≠ 0 := by dsimp [d]; omega
  obtain ⟨y, hy, hmin⟩ := exists_threshold_minimizer hk hq'
  let B := -log y / (k : ℝ)
  have hB : 0 ≤ B := div_nonneg (neg_nonneg.mpr (log_nonpos hy.1.le hy.2)) (by positivity)
  have hy' : exp (-(k : ℝ) * B) = y := by
    rw [show -(k : ℝ) * B = log y by dsimp [B]; field_simp, exp_log hy.1]
  let A := thresholdValue k q (exp (-(k : ℝ) * B))
  have hA : A < 2 := by dsimp only [A]; rw [hy', hmin]; exact hthreshold
  -- Half of the negative exponent is enough to absorb the square of the log window.
  let δ := (2 - A) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hexp : A + 2 * δ - 2 < 0 := by dsimp [δ]; linarith
  obtain ⟨K, hK, hEuler⟩ := primeWeight_eulerProduct_bound hq' hqk hB
  obtain ⟨M, hM, hMark⟩ := markPair_sum_bound hq' hqk hB
  let J := 1 + 64 * M * (3 / δ + 1) ^ (2 : ℕ)
  let H := K * (d : ℝ) ^ A * J
  let X (N : ℕ) := log (N : ℝ)
  have hX : Tendsto X atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlimit : Tendsto (fun N : ℕ => H * X N ^ (A + 2 * δ - 2)) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hX
    simpa only [Function.comp_apply, neg_neg, mul_zero] using hp.const_mul H
  apply tendsto_normalised_of_powers (deletionCount_mono kind hk') hd
  refine tendsto_const_nhds.squeeze' hlimit (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hX.eventually (eventually_ge_atTop (1 : ℝ)),
    hX.eventually (eventually_upper_band d), eventually_ge_atTop (2 : ℕ)] with N hXN hband hN
  let x := X N
  let T := 3 * log x
  let n := N ^ d
  let P := Nat.primesLE n
  let W := ∏ p ∈ P, ∑ j ∈ range (n + 1), exp (-primeCost k q B p j)
  let S := ∑ e ∈ exponentBox P n, markedWeight k q B x T P e
  have hnx : 1 ≤ x := hXN
  have hx : 0 < x := zero_lt_one.trans_le hnx
  have hT : 0 ≤ T := by dsimp [T]; positivity [log_nonneg hnx]
  have hn : 2 ≤ n := hN.trans (Nat.le_self_pow hd N)
  have hPN (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE hp
  have hW : W ≤ K * (d : ℝ) ^ A * x ^ A := by
    have hlog : log (n : ℝ) = (d : ℝ) * x := by simp [n, log_pow, x, X]
    simpa only [hlog, mul_rpow (by positivity : 0 ≤ (d : ℝ)) hx.le, ← mul_assoc] using hEuler n hn
  have hS : S ≤ W * (M * (T + 1) ^ 2) :=
    markedWeight_sum_le k q n B x T (fun p hp => (hPN p hp).pos)
      (fun C L => hMark n x T C L hT P hPN)
  have hweight := deletionCount_le_weighted kind hq' hqk (by omega : 0 < N) hB hT hband
  change (deletionCount kind k d n hk' : ℝ) * (x ^ 2 * exp (-(k : ℝ) * x)) ≤
    x ^ 2 * exp (-T) * W + 64 * S at hweight
  have hscale : exp (-(k : ℝ) * x) = ((N : ℝ) ^ k)⁻¹ := by
    change exp (-(k : ℝ) * log (N : ℝ)) = _
    rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by exact_mod_cast (show 0 < N by omega))]
  rw [hscale] at hweight
  change (deletionCount kind k d n hk' : ℝ) / (N : ℝ) ^ k ≤ H * x ^ (A + 2 * δ - 2)
  apply le_of_mul_le_mul_right ?_ (by positivity : 0 < x ^ (2 : ℕ))
  calc
    _ = (deletionCount kind k d n hk' : ℝ) * (x ^ 2 * ((N : ℝ) ^ k)⁻¹) := by ring
    _ ≤ x ^ 2 * exp (-T) * W + 64 * S := hweight
    _ ≤ x ^ 2 * exp (-T) * W + 64 * (W * (M * (T + 1) ^ 2)) := by gcongr
    _ = W * (x ^ 2 * exp (-T) + 64 * (M * (T + 1) ^ 2)) := by ring
    _ ≤ (K * (d : ℝ) ^ A * x ^ A) * (J * x ^ (2 * δ)) :=
      mul_le_mul hW (upper_bracket_le hnx hδ hM.le) (by positivity) (by positivity)
    _ = H * x ^ (A + 2 * δ - 2) * x ^ (2 : ℕ) := by
      have he : x ^ (A + 2 * δ - 2) * x ^ (2 : ℕ) = x ^ (A + 2 * δ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
        congr 1
        norm_num
      rw [mul_assoc H, he, Real.rpow_add hx]
      dsimp [H]
      ring

end Problem34
