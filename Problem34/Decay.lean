module

public import Problem34.Exchange
public import Problem34.RecordBound
public import Problem34.PrimeWindow
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The reciprocal-mass penalty from an independent record

If two good assignments coincide off the recorded slots, their log differences
on the record are uniformly bounded. Chebyshev's estimate and the minimum prime
scale thus control the weight of possible values in any one recorded position.
-/

open Finset Real
namespace Problem34
open scoped Classical
noncomputable section
variable {k : ℕ} {ι : Type} [Fintype ι]

/-- The allowed interval for the changes in all k row logarithms. -/
def logCompatible (v : ι → Fin k → ℝ) (B : ℝ) (p : ι → ℕ) : Prop :=
  ∀ j, |∑ x, log (p x) * v x j| ≤ B

/-- Outside the record the log differences vanish. -/
private theorem diff_log_sum (v : ι → Fin k → ℝ) {B : ℝ} {p r : ι → ℕ} {I : Finset ι}
    (hp : logCompatible v B p) (hr : logCompatible v B r) (h : agreeOff I p r)
    (j : Fin k) : |∑ x ∈ I, (log (p x) - log (r x)) * v x j| ≤ 2 * B := by
  rw [sum_subset (subset_univ I) (fun x _ hx => by rw [h x hx, sub_self, zero_mul])]
  simp only [sub_mul, sum_sub_distrib]
  exact (abs_sub _ _).trans ((add_le_add (hp j) (hr j)).trans_eq (two_mul B).symm)

/-- Bound reciprocal mass using the lower log cutoff and the diameter of the strip. -/
private theorem strip_diameter {s : Finset ℕ} {a T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp a ≤ log p)
    (hd : ∀ p ∈ s, ∀ r ∈ s, log p - log r ≤ T) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ ((T + 2) * (exp 1 * log 4)) * exp (-a) := by
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  obtain rfl | h := s.eq_empty_or_nonempty
  · rw [sum_empty]
    positivity
  · obtain ⟨r, hr, hm⟩ := exists_min_image s (fun p => log p) h
    have hw := prime_window_le (P := s) (a := log r) ht fun p hp =>
      ⟨(hs p hp).1, hm p hp, by linarith [hd p hp r hr]⟩
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), sum_mul]
    apply le_trans _ hw
    refine sum_le_sum fun p hp => ?_
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hs p hp).2 (by positivity)

/-- One constant works for all block counts and choices of independent slots. -/
theorem exists_log_diameter (F : Finset (Fin k → ℝ)) {B : ℝ} (hb : 0 ≤ B) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {ι : Type} [Fintype ι] (v : ι → Fin k → ℝ)
      (I : Finset ι), (∀ x ∈ I, v x ∈ F) → LinearIndepOn ℝ v I →
      ∀ p r, logCompatible v B p → logCompatible v B r → agreeOff I p r →
      ∀ i ∈ I, log (p i) - log (r i) ≤ T := by
  obtain ⟨K, hk, h⟩ := exists_record_bound F
  refine ⟨2 * B * K, by positivity, ?_⟩
  intro ι _ v I hv hlin p r hp hr hag i hi
  exact (le_abs_self _).trans (h v hv hlin (fun x => log (p x) - log (r x))
    (by positivity : 0 ≤ 2 * B) (diff_log_sum v hp hr hag) i hi)

/-- The joint log window gives a product of penalties under the resampling mass bound. -/
theorem compatible_penalty {v : ι → Fin k → ℝ} {I : Finset ι} {T B : ℝ}
    (ht : 0 ≤ T) (A : Finset (ι → ℕ)) (a : ι → ℝ)
    (ha : ∀ p ∈ A, ∀ x, Nat.Prime (p x) ∧ exp (a x) ≤ log (p x))
    (hl : ∀ i ∈ I, ∀ p ∈ A, 1 ≤ ∑ r ∈ A with agreeOff {i} p r, 1 / (r i : ℝ))
    (hd : ∀ p r, logCompatible v B p → logCompatible v B r → agreeOff I p r →
      ∀ i ∈ I, log (p i) - log (r i) ≤ T) :
    (∑ p ∈ A with logCompatible v B p, sampleWeight (fun t => 1 / (t : ℝ)) p) ≤
      (∏ i ∈ I, ((T + 2) * (exp 1 * log 4)) * exp (-(a i))) *
        ∑ p ∈ A, sampleWeight (fun t => 1 / (t : ℝ)) p := by
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  apply release_mass_le (fun _ => by positivity) A I _ (fun _ _ => by positivity)
    hl _ (filter_subset _ _)
  intro i hi u
  apply strip_diameter ht
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact ha x (mem_filter.mp (mem_filter.mp hx).1).1 i
  · intro p hp r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
    obtain ⟨hx, hxu⟩ := mem_filter.mp hx
    obtain ⟨hy, hyu⟩ := mem_filter.mp hy
    exact hd x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (fun j hj => (hxu j hj).trans (hyu j hj).symm) i hi

end
end Problem34
