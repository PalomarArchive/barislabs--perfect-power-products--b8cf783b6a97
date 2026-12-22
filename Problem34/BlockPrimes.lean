module

public import Problem34.SmallSamples

@[expose] public section

/-!
# A fixed supply of log-log prime intervals

Start far enough out that removing one prime per slot loses at most one
unit of mass. Consecutive intervals are disjoint even at their endpoints.
-/

open Real Finset
namespace Problem34
noncomputable section

/-- The prime interval used by one block of a sample. -/
def blockPrimes (s : ℕ) (R : ℝ) {m : ℕ} (i : Fin m) :=
  primeStrip (s + 1 + (i.val + 1 : ℝ) * R) (s + 1 + (i.val + 2 : ℝ) * R)

/-- Each prime belongs to at most one block. -/
theorem blockPrimes_disjoint (s : ℕ) {R : ℝ} (hr : 0 ≤ R) {m : ℕ}
    (i j : Fin m) (t : ℕ) (hi : t ∈ blockPrimes s R i) (hj : t ∈ blockPrimes s R j) :
    i = j := by
  suffices h : ∀ a b : Fin m, t ∈ blockPrimes s R a → t ∈ blockPrimes s R b →
      b.val ≤ a.val from Fin.ext (le_antisymm (h j i hj hi) (h i j hi hj))
  intro a b ha hb
  by_contra! h
  have h' : (a.val : ℝ) + 2 ≤ b.val + (1 : ℝ) := by
    exact_mod_cast (show a.val + 2 ≤ b.val + 1 by omega)
  have he := (mem_primeStrip.mp ha).2.2.trans
    (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right h' hr) _))
  exact (mem_primeStrip.mp hb).2.1.not_ge he

/-- The mass still available after excluding up to s primes. -/
theorem blockPrimes_mass {H : ℝ} (hH : 1 ≤ H)
    (hstrip : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |(∑ p ∈ primeStrip a b, 1 / (p : ℝ)) - (b - a)| ≤ H)
    {M : ℝ} (hm : 1 ≤ M) (s : ℕ) {m : ℕ}
    (i : Fin m) (D : Finset ℕ) (hd : D.card ≤ s) :
    M ≤ ∑ t ∈ blockPrimes s (M + (H + 1)) i \ D, 1 / (t : ℝ) := by
  let R := M + (H + 1)
  let a := s + 1 + (i.val + 1 : ℝ) * R
  let b := s + 1 + (i.val + 2 : ℝ) * R
  have hr : 0 ≤ R := by unfold R; linarith
  have ha : (s : ℝ) + 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have he : b - a = R := by unfold a b; ring
  have hmass := (abs_le.mp (hstrip a b (by linarith) (by linarith))).1
  let P := primeStrip a b
  have hremove : ∑ p ∈ P ∩ D, 1 / (p : ℝ) ≤ 1 := by
    have hs : (0 : ℝ) < s + 1 := by positivity
    calc
      _ ≤ ∑ _ ∈ P ∩ D, 1 / ((s : ℝ) + 1) := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le hs ?_
        obtain ⟨hpr, hp', _⟩ := mem_primeStrip.mp (mem_inter.mp hp).1
        have hpos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        linarith [add_one_le_exp a, log_le_sub_one_of_pos hpos]
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hs, one_mul]
        have hc : (P ∩ D).card ≤ s := (card_le_card inter_subset_right).trans hd
        exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)
  change M ≤ ∑ t ∈ P \ D, 1 / (t : ℝ)
  have ht := sum_inter_add_sum_sdiff P D (fun t => 1 / (t : ℝ))
  change -H ≤ (∑ t ∈ P, 1 / (t : ℝ)) - (b - a) at hmass
  rw [he] at hmass
  unfold R at hmass
  linarith

end
end Problem34
