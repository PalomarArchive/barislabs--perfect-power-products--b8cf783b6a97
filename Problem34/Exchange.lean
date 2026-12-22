module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Releasing the recorded slots one by one

For any good assignment, suppose one slot can be resampled in the ambient
family with mass at least one. If the good values at that slot have mass at
most D, double counting bounds the good mass by D times the resampled mass.
The proof imposes no independence assumption on the ambient family.
-/

open Finset
namespace Problem34
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Weight of a complete assignment. -/
def sampleWeight (w : ℕ → ℝ) (u : ι → ℕ) := ∏ i, w (u i)

/-- Agreement at all slots outside I. -/
def agreeOff (I : Finset ι) (u v : ι → ℕ) : Prop := ∀ i ∉ I, u i = v i

/-- On a one-slot fibre, swapping the two slot factors leaves the product unchanged. -/
private theorem exchange_weight {i : ι} {u v : ι → ℕ} (w : ℕ → ℝ)
    (h : agreeOff {i} u v) : sampleWeight w u * w (v i) = sampleWeight w v * w (u i) := by
  unfold sampleWeight
  have he : ∏ j ∈ univ.erase i, w (u j) = ∏ j ∈ univ.erase i, w (v j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [h j (by simpa using (mem_erase.mp hj).1)]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j => w (v j)) (mem_univ i),
    he, mul_right_comm]

/-- Double count the resampling of one slot. -/
theorem exchange_mass_le (G H : Finset (ι → ℕ)) {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (i : ι) (D : ℝ)
    (hl : ∀ u ∈ G, 1 ≤ ∑ v ∈ H with agreeOff {i} u v, w (v i))
    (hu : ∀ v ∈ H, (∑ u ∈ G with agreeOff {i} u v, w (u i)) ≤ D) :
    ∑ u ∈ G, sampleWeight w u ≤ D * ∑ v ∈ H, sampleWeight w v := by
  have hpos (u : ι → ℕ) : 0 ≤ sampleWeight w u := prod_nonneg fun j _ => hw _
  calc
    _ ≤ ∑ u ∈ G, ∑ v ∈ H with agreeOff {i} u v, sampleWeight w u * w (v i) := by
      refine sum_le_sum fun u hu' => ?_
      rw [← mul_sum]
      exact le_mul_of_one_le_right (hpos u) (hl u hu')
    _ = ∑ v ∈ H, ∑ u ∈ G with agreeOff {i} u v, sampleWeight w v * w (u i) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      split
      · exact exchange_weight w ‹_›
      · rfl
    _ ≤ _ := by
      rw [mul_comm, sum_mul]
      refine sum_le_sum fun v hv => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hu v hv) (hpos v)

omit [Fintype ι] in
/-- Values of a slot uniquely specify the assignments within any one-slot fibre. -/
theorem slot_sum_eq_image (G : Finset (ι → ℕ)) (w : ℕ → ℝ) (v : ι → ℕ) (i : ι) :
    (∑ u ∈ G with agreeOff {i} u v, w (u i)) =
      ∑ p ∈ (G.filter fun u => agreeOff {i} u v).image (fun u => u i), w p := by
  rw [sum_image]
  intro x hx y hy he
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ he
  have hj' : j ∉ ({i} : Finset ι) := by simpa using hj
  exact ((mem_filter.mp hx).2 j hj').trans ((mem_filter.mp hy).2 j hj').symm

/-- The simultaneous mass penalty factors over the constrained positions. -/
theorem release_mass_le {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (A : Finset (ι → ℕ)) (I : Finset ι) (D : ι → ℝ)
    (hd : ∀ i ∈ I, 0 ≤ D i)
    (hl : ∀ i ∈ I, ∀ u ∈ A, 1 ≤ ∑ v ∈ A with agreeOff {i} u v, w (v i))
    (G : Finset (ι → ℕ)) (hg : G ⊆ A)
    (hu : ∀ i ∈ I, ∀ v : ι → ℕ,
      (∑ p ∈ (G.filter fun u => agreeOff I u v).image (fun u => u i), w p) ≤ D i) :
    ∑ u ∈ G, sampleWeight w u ≤ (∏ i ∈ I, D i) * ∑ v ∈ A, sampleWeight w v := by
  induction I using Finset.induction_on generalizing G with
  | empty =>
    rw [prod_empty, one_mul]
    exact sum_le_sum_of_subset_of_nonneg hg fun u _ _ => prod_nonneg fun _ _ => hw _
  | @insert i I hi ih =>
    let H := A.filter fun v => ∃ u ∈ G, agreeOff {i} u v
    have hh : H ⊆ A := filter_subset _ _
    have h₁ : ∑ u ∈ G, sampleWeight w u ≤ D i * ∑ v ∈ H, sampleWeight w v := by
      apply exchange_mass_le G H hw i
      · intro u hgu
        apply (hl i (mem_insert_self _ _) u (hg hgu)).trans
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hw _
        intro v hv
        obtain ⟨hv, ha⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv, u, hgu, ha⟩, ha⟩
      · intro v _
        rw [slot_sum_eq_image]
        apply le_trans _ (hu i (mem_insert_self _ _) v)
        refine sum_le_sum_of_subset_of_nonneg (image_mono _ ?_) fun _ _ _ => hw _
        intro u h
        obtain ⟨hg', ha⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hg', fun j hj => ha j fun hji =>
          hj (singleton_subset_iff.mpr (mem_insert_self i I) hji)⟩
    rw [prod_insert hi, mul_assoc]
    apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ (hd i (mem_insert_self _ _))
    apply ih (fun j hj => hd j (mem_insert_of_mem hj))
      (fun j hj => hl j (mem_insert_of_mem hj)) H hh
    intro j hj v
    apply le_trans _ (hu j (mem_insert_of_mem hj) v)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hw _
    intro p hp
    obtain ⟨u, hu', rfl⟩ := mem_image.mp hp
    obtain ⟨hu', huv⟩ := mem_filter.mp hu'
    obtain ⟨x, hx, hxu⟩ := (mem_filter.mp hu').2
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, hxu j ?_⟩
    · intro l hl'
      simp only [mem_insert, not_or] at hl'
      exact (hxu l (by simpa using hl'.1)).trans (huv l hl'.2)
    · exact fun h => hi ((mem_singleton.mp h) ▸ hj)

end
end Problem34
