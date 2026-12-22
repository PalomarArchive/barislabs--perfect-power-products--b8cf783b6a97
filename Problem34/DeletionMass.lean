module

public import Problem34.WeightedBlocks
public import Problem34.BalanceCollision
public import Problem34.Collisions

@[expose] public section

/-!
# Turning the average collision bound into a deletion bound

At each row the fibre is bounded by the number of compatible relabellings
times the number of permutations of the large primes. Average over all
labels before applying Cauchy–Schwarz, so no maximum degree is needed.
-/

namespace Problem34
open Real Finset Filter
open scoped Classical

variable {k q : ℕ} {H : ℝ}

/-- Cancel one copy of the positive mass from the collision inequality. -/
private theorem cancel_mass {a b X Z Y : ℝ} (ha : 0 < a) (hx : 0 < X) (hz : 0 < Z)
    (h : (a * X * Z) ^ 2 ≤ b * X * Y * Z) : X * Z ≤ b / a ^ 2 * Y := by
  apply le_of_mul_le_mul_right _ (show 0 < a ^ 2 * X * Z by positivity)
  calc
    _ = (a * X * Z) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

/-- The deletion count dominates the total mass up to the average overlap cost. -/
theorem eventually_deletion_mass (hk : 0 < k) (hq : 0 < q) (hH : 0 ≤ H)
    (b : PrimeBlock k q H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {m : ℕ}
      {A : Finset (Fin m × PatternSlot b.copies → ℕ)},
      SampleSupply b.mass (b.mass + H) N A →
      let s : ℝ := Fintype.card (PatternSlot b.copies)
      (N : ℝ) ^ k / log N ^ k * ((b.mass : ℝ) ^ Fintype.card (PatternSlot b.copies)) ^ m ≤
        C * (deletionCount .distinct k (k + q) (N ^ (k + q)) hk : ℝ) *
          ((m * (s * s) + 1) ^ k * b.score ^ m) := by
  let s : ℝ := Fintype.card (PatternSlot b.copies)
  let B := (k + q : ℝ) * log 8
  let F : ℝ := Fintype.card (Equiv.Perm (Fin k))
  let a := (log 2 / 8) ^ k
  let u := (3 * log 4) ^ k
  have hlog : 0 < log 8 := log_pos (by norm_num)
  obtain ⟨K, hK, hbound⟩ := compatibleMoves_bound (slotVector b.copies)
    (show 0 ≤ B by unfold B; positivity) (by positivity : 0 ≤ (b.mass : ℝ) + H)
    b.score_pos.le b.score_bound
  have hF : 0 < F := Nat.cast_pos.mpr Fintype.card_pos
  have hu : 0 < u := pow_pos (mul_pos (by norm_num) (log_pos (by norm_num))) _
  have ha : 0 < a := pow_pos (div_pos (log_pos (by norm_num)) (by norm_num)) _
  let C := (k : ℝ) * k * F * u * K
  refine ⟨C / a ^ 2, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 81, eventually_block_sums b.copies hq] with N hn hs
  intro m A hA
  let E := blockConstructions b.copies N A
  let t := blockTuple (m := m) b.copies
  let X := (N : ℝ) ^ k / log N ^ k
  let Z := ∑ p ∈ A, reciprocalWeight p
  let Y := (m * (s * s) + 1) ^ k * b.score ^ m
  let D : ℝ := deletionCount .distinct k (k + q) (N ^ (k + q)) hk
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hx : 0 < X := div_pos (pow_pos (zero_lt_one.trans hN) _) (pow_pos (log_pos hN) _)
  have hz : 0 < Z := lt_of_lt_of_le
    (pow_pos (pow_pos (Nat.cast_pos.mpr b.mass_pos) _) _) hA.mass
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have he : a * X * Z ≤ E.card := by
    simpa [E, a, X, Z] using (hs hA (fun _ => 1) (fun _ => zero_le_one)).1
  have hrow (i : Fin k) :
      ∑ e ∈ E, ((E.filter fun r => t r i = t e i).card : ℝ) ≤ F * (u * X * (K * Y * Z)) := by
    let f := fun p : Fin m × PatternSlot b.copies → ℕ =>
      ((compatibleMoves (slotVector b.copies) i B p).card : ℝ)
    have hmul : ∑ p ∈ A, reciprocalWeight p * f p ≤ K * Y * Z := by
      simpa only [Y, s, mul_assoc] using hbound m A
        (fun p hp x => ⟨hA.prime p hp x, hA.large p hp x⟩) hA.resample i
    calc
      _ ≤ ∑ e ∈ E, F * f e.1 := by
        refine sum_le_sum fun e he' => ?_
        have h := card_blockConstructions_row_fibre_le hn hq b.symmetric
          (fun p hp => ⟨hA.inj p hp, hA.prime p hp, hA.small p hp⟩) hA.same he' i
        exact (Nat.cast_le.mpr h).trans_eq (Nat.cast_mul _ _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((hs hA f (fun _ => Nat.cast_nonneg _)).2.trans
          (mul_le_mul_of_nonneg_left hmul (mul_pos hu hx).le)) hF.le
  have ht (e) (he' : e ∈ E) := blockTuple_spec hn hq he'
    (hA.prime _ (mem_blockConstructions.mp he').1) (hA.small _ (mem_blockConstructions.mp he').1)
  have hc := deletionCount_collision_bound hk E t (fun e h => (ht e h).2.1)
    (fun e h => (ht e h).1)
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  have htot := sum_le_sum (s := univ) (fun i _ => hrow i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  apply (mul_le_mul_of_nonneg_left hA.mass hx.le).trans
  change X * Z ≤ C / a ^ 2 * D * Y
  rw [div_mul_eq_mul_div C]
  apply cancel_mass ha hx hz
  calc
    _ ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) he _
    _ ≤ _ := hc'
    _ ≤ (k : ℝ) * D * (k * (F * (u * X * (K * Y * Z)))) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by unfold C; ring

end Problem34
