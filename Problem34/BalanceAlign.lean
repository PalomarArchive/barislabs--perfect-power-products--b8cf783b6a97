module

public import Problem34.BalanceTuple
public import Mathlib.Logic.Equiv.Set

@[expose] public section

/-!
# Aligning two constructions with an equal row

Split the shared prime support at the common cutoff. Matching the two sets of labels
makes the large-prime contributions cancel in the aligned difference of row logarithms.
-/

namespace Problem34

open Finset Real
open scoped BigOperators

noncomputable section

variable {S : Type*} [Fintype S] {k q : ℕ}

private theorem equiv_of_range_eq {A : Type*} {f g : A → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : Set.range f = Set.range g) :
    ∃ eSmall : Equiv.Perm A, ∀ a, f a = g (eSmall a) := by
  let e := Equiv.ofInjective f hf
  let e' := Equiv.ofInjective g hg
  let ρ : ↥(Set.range f) ≃ ↥(Set.range g) := Equiv.subtypeEquivRight (fun x => by rw [hfg])
  refine ⟨e.trans (ρ.trans e'.symm), fun a => ?_⟩
  have h := e'.apply_symm_apply (ρ (e a))
  exact (congrArg Subtype.val h).symm

private theorem log_balancedTuple (c : S → Fin k → ℕ) {p : S → ℕ} {P : Fin k → ℕ}
    (hp : ∀ s, 0 < p s) (hP : ∀ j, 0 < P j) (i : Fin k) :
    log (balancedTuple q c p P i) =
      (∑ s, (1 + (c s i : ℝ)) * log (p s)) + (∑ j, log (P j)) + (q : ℝ) * log (P i) := by
  have hn (s : S) : (p s : ℝ) ≠ 0 := by exact_mod_cast (hp s).ne'
  have hN (j : Fin k) : (P j : ℝ) ≠ 0 := by exact_mod_cast (hP j).ne'
  have hs : (smallPrimeRow c p i : ℝ) ≠ 0 := by exact_mod_cast (smallPrimeRow_pos c hp i).ne'
  have hM : (∏ j, (P j : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hN j)
  rw [balancedTuple, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    log_mul (mul_ne_zero hs hM) (pow_ne_zero _ (hN i)), log_mul hs hM,
    log_prod (fun j _ => hN j), log_pow, smallPrimeRow, Nat.cast_prod,
    log_prod (fun s _ => by push_cast; exact pow_ne_zero _ (hn s))]
  simp only [Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]

/-- Equal rows force matching large and small labels and bound the aligned log displacement. -/
theorem balancedTuple_align_of_row_eq {c c' : S → Fin k → ℕ} {p p' : S → ℕ}
    {P P' : Fin k → ℕ} {B N : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hp : ∀ s, (p s).Prime) (hp' : ∀ s, (p' s).Prime)
    (hP : ∀ j, (P j).Prime) (hP' : ∀ j, (P' j).Prime)
    (hpinj : Function.Injective p) (hpinj' : Function.Injective p')
    (hPinj : Function.Injective P) (hPinj' : Function.Injective P')
    (hsmall : ∀ s, (p s : ℝ) ≤ B) (hsmall' : ∀ s, (p' s : ℝ) ≤ B)
    (hlarge : ∀ j, B < (P j : ℝ)) (hlarge' : ∀ j, B < (P' j : ℝ))
    (hrows : ∀ j, N ^ (k + q) / 8 ^ (k + q) ≤ (balancedTuple q c p P j : ℝ) ∧
      (balancedTuple q c p P j : ℝ) ≤ N ^ (k + q))
    (hrows' : ∀ j, N ^ (k + q) / 8 ^ (k + q) ≤ (balancedTuple q c' p' P' j : ℝ) ∧
      (balancedTuple q c' p' P' j : ℝ) ≤ N ^ (k + q))
    {i : Fin k} (heq : balancedTuple q c p P i = balancedTuple q c' p' P' i) :
    ∃ eLarge : Equiv.Perm (Fin k), ∃ eSmall : Equiv.Perm S,
      eLarge i = i ∧ (∀ j, P j = P' (eLarge j)) ∧ (∀ s, p s = p' (eSmall s)) ∧
      (∀ s, c s i = c' (eSmall s) i) ∧
      ∀ j, |∑ s, ((c' (eSmall s) (eLarge j) : ℝ) - c s j) * log (p s)| ≤ (k + q : ℝ) * log 8 := by
  have hsep (s : S) (j : Fin k) : p s ≠ P j := by
    exact_mod_cast ((hsmall s).trans_lt (hlarge j)).ne
  have hsep' (s : S) (j : Fin k) : p' s ≠ P' j := by
    exact_mod_cast ((hsmall' s).trans_lt (hlarge' j)).ne
  have hsupp (r : ℕ) : r ∈ Set.range p ∪ Set.range P ↔ r ∈ Set.range p' ∪ Set.range P' := by
    rw [← factorization_balancedTuple_pos_iff (q := q) c hp hP hpinj hPinj hsep i r,
      ← factorization_balancedTuple_pos_iff (q := q) c' hp' hP' hpinj' hPinj' hsep' i r, heq]
  have hranges (r : ℕ) : (r ∈ Set.range p ↔ r ∈ Set.range p') ∧
      (r ∈ Set.range P ↔ r ∈ Set.range P') := by
    by_cases hr : (r : ℝ) ≤ B
    · have h : r ∉ Set.range P := by rintro ⟨j, rfl⟩; exact (hlarge j).not_ge hr
      have h' : r ∉ Set.range P' := by rintro ⟨j, rfl⟩; exact (hlarge' j).not_ge hr
      simpa [h, h'] using hsupp r
    · have h : r ∉ Set.range p := by rintro ⟨s, rfl⟩; exact hr (hsmall s)
      have h' : r ∉ Set.range p' := by rintro ⟨s, rfl⟩; exact hr (hsmall' s)
      simpa [h, h'] using hsupp r
  obtain ⟨eLarge, hLarge⟩ := equiv_of_range_eq hPinj hPinj' (Set.ext fun r => (hranges r).2)
  obtain ⟨eSmall, hSmall⟩ := equiv_of_range_eq hpinj hpinj' (Set.ext fun r => (hranges r).1)
  have hfix : eLarge i = i := by
    have hfac := congrArg (fun n : ℕ => n.factorization (P i)) heq
    rw [factorization_balancedTuple_large c hp hP hPinj hsep,
      hLarge i, factorization_balancedTuple_large c' hp' hP' hPinj' hsep', if_pos rfl] at hfac
    by_contra h
    rw [if_neg (Ne.symm h)] at hfac
    omega
  have hfixed (s : S) : c s i = c' (eSmall s) i := by
    have hfac := congrArg (fun n : ℕ => n.factorization (p s)) heq
    rw [factorization_balancedTuple_small c hp hP hpinj hsep,
      hSmall s, factorization_balancedTuple_small c' hp' hP' hpinj' hsep'] at hfac
    omega
  refine ⟨eLarge, eSmall, hfix, hLarge, hSmall, hfixed, fun j => ?_⟩
  have hlog := log_balancedTuple (q := q) c (fun s => (hp s).pos) (fun j => (hP j).pos) j
  have hlog' :=
    log_balancedTuple (q := q) c' (fun s => (hp' s).pos) (fun j => (hP' j).pos) (eLarge j)
  have hs : (∑ s, (1 + (c' s (eLarge j) : ℝ)) * log (p' s)) =
      ∑ s, (1 + (c' (eSmall s) (eLarge j) : ℝ)) * log (p s) := by
    rw [← Equiv.sum_comp eSmall (fun s => (1 + (c' s (eLarge j) : ℝ)) * log (p' s))]
    exact sum_congr rfl fun s _ => by rw [hSmall s]
  have hbiglog : (∑ j, log (P' j)) = ∑ j, log (P j) := by
    rw [← Equiv.sum_comp eLarge (fun j => log (P' j))]
    exact sum_congr rfl fun j _ => by rw [hLarge j]
  rw [hs, hbiglog, ← hLarge j] at hlog'
  have hdiff : (∑ s, ((c' (eSmall s) (eLarge j) : ℝ) - c s j) * log (p s)) =
      log (balancedTuple q c' p' P' (eLarge j)) - log (balancedTuple q c p P j) := by
    rw [hlog, hlog']
    simp_rw [sub_mul, sum_sub_distrib, add_mul, sum_add_distrib]
    ring
  rw [hdiff, abs_le]
  have hlop : (0 : ℝ) < N ^ (k + q) / 8 ^ (k + q) := by positivity
  have h₀ := log_le_log hlop (hrows j).1
  have h₀' := log_le_log hlop (hrows' (eLarge j)).1
  have h₁ := log_le_log (hlop.trans_le (hrows j).1) (hrows j).2
  have h₁' := log_le_log (hlop.trans_le (hrows' (eLarge j)).1) (hrows' (eLarge j)).2
  rw [log_div (pow_ne_zero _ hN.ne') (by positivity), log_pow, log_pow] at h₀ h₀'
  rw [log_pow] at h₁ h₁'
  push_cast at h₀ h₀' h₁ h₁'
  exact ⟨by linarith, by linarith⟩

end

end Problem34
