module

public import Problem34.EntropyWitness
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! Finite pushforward and mixture operations for changing the total exponent
of a symmetric witness without reducing the relevant entropies. -/

open Finset Real
open scoped Classical

namespace Problem34

/-- Push a finite weight vector forward under a map. -/
noncomputable def pushMass {α β : Type*} [Fintype α] (f : α → β) (P : α → ℝ) (b : β) : ℝ :=
  ∑ a, if f a = b then P a else 0

/-- Pushforward preserves nonnegativity. -/
theorem pushMass_nonneg {α β : Type*} [Fintype α] (f : α → β) {P : α → ℝ}
    (hP : ∀ a, 0 ≤ P a) (b : β) : 0 ≤ pushMass f P b := by
  unfold pushMass
  exact sum_nonneg fun a _ => ite_nonneg (hP a) le_rfl

/-- Pushforward preserves total mass. -/
theorem sum_pushMass {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (P : α → ℝ) :
    ∑ b, pushMass f P b = ∑ a, P a := by
  unfold pushMass
  rw [sum_comm]
  simp

/-- Pushforwards compose. -/
theorem pushMass_comp {α β γ : Type*} [Fintype α] [Fintype β] (f : α → β) (g : β → γ)
    (P : α → ℝ) : pushMass g (pushMass f P) = pushMass (g ∘ f) P := by
  funext c
  unfold pushMass
  calc
    _ = ∑ b, ∑ a, if f a = b then (if g b = c then P a else 0) else 0 := by
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : g b = c <;> simp [hb]
    _ = _ := by rw [sum_comm]; simp

/-- Permuting the domain of a pushforward and its weights preserves all image weights. -/
theorem pushMass_precomp_equiv {α β : Type*} [Fintype α]
    (σ : Equiv.Perm α) (f : α → β) (P : α → ℝ) :
    pushMass (f ∘ σ) (P ∘ σ) = pushMass f P := by
  funext b
  exact Equiv.sum_comp σ (fun a => if f a = b then P a else 0)

/-- Injective pushforward preserves finite entropy. -/
theorem finiteEntropy_pushMass_injective {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (P : α → ℝ) :
    finiteEntropy (pushMass f P) = finiteEntropy P := by
  unfold finiteEntropy
  calc
    _ = ∑ b ∈ (univ : Finset α).image f, negMulLog (pushMass f P b) := by
      apply Eq.symm (sum_subset (subset_univ _) ?_)
      intro b _ hb
      have hn (a : α) : f a ≠ b := fun he => hb (mem_image.mpr ⟨a, mem_univ _, he⟩)
      simp [pushMass, hn]
    _ = _ := by
      rw [sum_image (fun a _ b _ h => hf h)]
      exact sum_congr rfl fun a _ => by simp [pushMass, hf.eq_iff]

/-- The uniform mixture of `k` finite weight vectors. -/
noncomputable def averageMass {α : Type*} {k : ℕ} (P : Fin k → α → ℝ) (a : α) : ℝ :=
  (∑ i, P i a) / (k : ℝ)

/-- Taking a finite uniform mixture commutes with pushforward. -/
theorem pushMass_averageMass {α β : Type*} [Fintype α] {k : ℕ}
    (f : α → β) (P : Fin k → α → ℝ) :
    pushMass f (averageMass P) = averageMass (fun i => pushMass f (P i)) := by
  funext b
  unfold pushMass averageMass
  calc
    _ = (∑ a, ∑ i, if f a = b then P i a else 0) / (k : ℝ) := by
      rw [sum_div]
      exact sum_congr rfl fun a _ => by by_cases h : f a = b <;> simp [h]
    _ = _ := by rw [sum_comm]

/-- A uniform mixture has at least the mean entropy of its terms. -/
theorem mean_finiteEntropy_le {α : Type*} [Fintype α] {k : ℕ} (hk : 0 < k)
    {P : Fin k → α → ℝ} (hP : ∀ i a, 0 ≤ P i a) :
    (∑ i, finiteEntropy (P i)) / (k : ℝ) ≤ finiteEntropy (averageMass P) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : (∑ _ : Fin k, (k : ℝ)⁻¹) = 1 := by
    simp [nsmul_eq_mul, mul_inv_cancel₀ hk'.ne']
  have hpoint (a : α) : (∑ i, negMulLog (P i a)) / (k : ℝ) ≤
      negMulLog (averageMass P a) := by
    have h := concaveOn_negMulLog.le_map_sum (t := (univ : Finset (Fin k)))
      (w := fun _ => (k : ℝ)⁻¹) (p := fun i => P i a)
      (fun _ _ => (inv_pos.mpr hk').le) hsum (fun i _ => hP i a)
    simp only [smul_eq_mul] at h
    rw [← mul_sum, ← mul_sum] at h
    simpa only [mul_comm (k : ℝ)⁻¹, div_eq_mul_inv, averageMass] using h
  unfold finiteEntropy
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  exact sum_le_sum fun a _ => by simpa only [div_eq_mul_inv] using hpoint a

/-- A coordinate marginal is a pushforward. -/
theorem patternMarginal_eq_pushMass {k q : ℕ} (P : WitnessPattern k q → ℝ) (i : Fin k) :
    patternMarginal P i = pushMass (fun c : WitnessPattern k q => c.val i) P := by
  funext j
  unfold patternMarginal pushMass
  exact sum_congr rfl fun c _ => by by_cases h : c.val i = j <;> simp [h]

end Problem34
