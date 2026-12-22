module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The binomial law with parameter `v/k` is maximal at `v`. Its largest
term has mass at least `1/(k+1)`, giving the entropy lower bound on `choose`. -/

open Finset Real

namespace Problem34

private def binomialModeTerm (k v j : ℕ) : ℕ := k.choose j * v ^ j * (k - v) ^ (k - j)

private theorem binomialModeTerm_step {k v j : ℕ} (hj : j < k) :
    binomialModeTerm k v (j + 1) * ((j + 1) * (k - v)) =
      binomialModeTerm k v j * ((k - j) * v) := by
  unfold binomialModeTerm
  rw [pow_succ v, show k - j = k - (j + 1) + 1 by omega, pow_succ (k - v)]
  calc
    _ = (k.choose (j + 1) * (j + 1)) * (v ^ j * v * ((k - v) ^ (k - (j + 1)) * (k - v))) :=
      by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; rw [show k - j = k - (j + 1) + 1 by omega]; ring

private theorem binomialModeTerm_max {k v j : ℕ} (hv : v < k) (hj : j ≤ k) :
    binomialModeTerm k v j ≤ binomialModeTerm k v v := by
  have hmono {i : ℕ} (hi : i < v) : binomialModeTerm k v i ≤ binomialModeTerm k v (i + 1) := by
    have hm : (i + 1) * (k - v) ≤ (k - i) * v := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul (Nat.succ_le_of_lt hi)
        (Nat.sub_le_sub_left hi.le k)
    have h := Nat.mul_le_mul_left (binomialModeTerm k v i) hm
    rw [← binomialModeTerm_step (v := v) (hi.trans hv)] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (Nat.succ_pos i) (Nat.sub_pos_of_lt hv))
  have hanti {i : ℕ} (hvi : v ≤ i) (hi : i < k) :
      binomialModeTerm k v (i + 1) ≤ binomialModeTerm k v i := by
    have hm : (k - i) * v ≤ (i + 1) * (k - v) := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul (hvi.trans i.le_succ)
        (Nat.sub_le_sub_left hvi k)
    have h := Nat.mul_le_mul_left (binomialModeTerm k v i) hm
    rw [← binomialModeTerm_step (v := v) hi] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (Nat.succ_pos i) (Nat.sub_pos_of_lt hv))
  rcases le_total j v with hjv | hvj
  · have h (b : ℕ) (hb : b ≤ v) : ∀ a ≤ b, binomialModeTerm k v a ≤ binomialModeTerm k v b := by
      induction b with
      | zero =>
        intro a ha
        obtain rfl : a = 0 := by omega
        exact le_rfl
      | succ b ih =>
        intro a ha
        by_cases he : a = b + 1
        · simp [he]
        exact (ih (by omega) a (by omega)).trans (hmono (by omega))
    exact h v le_rfl j hjv
  · induction j, hvj using Nat.le_induction with
    | base => exact le_rfl
    | succ j h₁ ih => exact (hanti h₁ (by omega)).trans (ih (by omega))

/-- The logarithm of the binomial coefficient is at least the entropy estimate
minus the loss for the number of possible outcomes. -/
theorem binEntropy_choose_lower {k v : ℕ} (hv₀ : 0 < v) (hv : v < k) :
    (k : ℝ) * binEntropy ((v : ℝ) / k) - log ((k : ℝ) + 1) ≤ log (k.choose v : ℝ) := by
  have hk : 0 < k := hv₀.trans hv
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv₀
  have hvk : (v : ℝ) < k := by exact_mod_cast hv
  have hw : (0 : ℝ) < (k - v : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hv
  have hchoose : (0 : ℝ) < k.choose v := by exact_mod_cast Nat.choose_pos hv.le
  have hsum : k ^ k = ∑ j ∈ range (k + 1), binomialModeTerm k v j := by
    calc
      _ = (v + (k - v)) ^ k := by congr 1; omega
      _ = _ := by
        rw [add_pow]
        exact sum_congr rfl fun j _ => by simp only [binomialModeTerm, Nat.cast_id]; ring
  have hmax : k ^ k ≤ (k + 1) * binomialModeTerm k v v := by
    rw [hsum]
    refine (sum_le_sum fun j hj => binomialModeTerm_max hv (mem_range_succ_iff.mp hj)).trans_eq ?_
    simp
  have hreal : (k : ℝ) ^ k ≤ ((k : ℝ) + 1) * (k.choose v : ℝ) * (v : ℝ) ^ v *
      ((k - v : ℕ) : ℝ) ^ (k - v) := by
    have h' : (↑(k ^ k) : ℝ) ≤ (↑((k + 1) * binomialModeTerm k v v) : ℝ) := by exact_mod_cast hmax
    simp only [binomialModeTerm] at h'
    push_cast at h'
    simpa only [mul_assoc] using h'
  have hlog := log_le_log (pow_pos hk' _) hreal
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) hchoose.ne', log_pow, log_pow, log_pow, Nat.cast_sub hv.le] at hlog
  have hw' : 0 < (k : ℝ) - v := sub_pos.mpr hvk
  have hform : (k : ℝ) * binEntropy ((v : ℝ) / k) =
      (k : ℝ) * log k - v * log v - ((k : ℝ) - v) * log ((k : ℝ) - v) := by
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    rw [show 1 - (v : ℝ) / k = ((k : ℝ) - v) / k by rw [sub_div, div_self hk'.ne'],
      log_div hv'.ne' hk'.ne',
      log_div hw'.ne' hk'.ne']
    field_simp
    ring
  rw [hform]
  linarith

end Problem34
