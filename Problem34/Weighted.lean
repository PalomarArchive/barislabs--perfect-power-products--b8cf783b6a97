module

public import Problem34.Band

@[expose] public section

/-!
# The two sums controlling both deletion counts

The low-cost set injects into the finite exponent box. Its scaled size is bounded
by an Euler product and a sum with two marked primes.
-/

open Finset Real
namespace Problem34
open scoped Classical

/-- The deletion bound over the dth powers reduces to two weighted sums. -/
theorem deletionCount_le_weighted (kind : TupleKind) {k q N : ℕ}
    (hq : 0 < q) (hqk : q < k) (hN : 0 < N) {B T : ℝ} (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hsmall : 8 * (k + q : ℕ) * T ≤ log N) :
    let X := log N
    let n := N ^ (k + q)
    let P := Nat.primesLE n
    (deletionCount kind k (k + q) n (by omega) : ℝ) * (X ^ 2 * exp (-(k : ℝ) * X)) ≤
      X ^ 2 * exp (-T) * (∏ p ∈ P, ∑ j ∈ range (n + 1), exp (-primeCost k q B p j)) +
      64 * ∑ e ∈ exponentBox P n, markedWeight k q B X T P e := by
  intro X n P
  have hk : 0 < k := hq.trans hqk
  have hX : 0 ≤ X := log_nonneg (by exact_mod_cast hN)
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2.pos
  let D := lowCostSet k q B P n
  have hs : D ⊆ Icc 1 n := filter_subset _ _
  let f := fun a : ℕ => fun p => a.factorization p
  have him : D.image f ⊆ exponentBox P n :=
    image_subset_iff.mpr fun _ ha => factorization_mem_box (hs ha)
  have hc : deletionCount kind k (k + q) n hk ≤ (D.image f).card := by
    rw [card_image_of_injOn (factorization_injOn hs)]
    exact deletionCount_le_lowCostSet kind hk hqk.le B hp n
  rw [← box_weight, mul_sum, mul_sum, ← sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg him ?_)
  · refine sum_le_sum fun e he => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    have ha' := mem_Icc.mp (hs ha)
    refine deletion_charge hq hqk hB hX hT hsmall hp (mem_filter.mp ha).2 ?_
    dsimp only [f, X]
    rw [vectorLog_factorization (Nat.ne_of_gt ha'.1) (primes_cover (hs ha)) hp,
      ← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (by exact_mod_cast ha'.1) (by exact_mod_cast ha'.2)
  · intro e _ _
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (markedWeight_nonneg _ _ _ _ _ hp e))

end Problem34
