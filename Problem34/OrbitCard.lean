module

public import Problem34.PatternOrbit
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma

@[expose] public section

/-! Choosing the coordinates of the high entries and then the ones gives
a binomial-product lower bound for each orbit size. -/

open Finset
open scoped Classical

namespace Problem34

private abbrev CoordinatePair (k : ℕ) := Σ _ : Finset (Fin k), Finset (Fin k)

private def coordinatePairs (k v r : ℕ) : Finset (CoordinatePair k) :=
  ((univ : Finset (Fin k)).powersetCard v).sigma fun A => (univ \ A).powersetCard r

private theorem coordinatePairs_spec {k v r : ℕ} {z : CoordinatePair k}
    (hz : z ∈ coordinatePairs k v r) : z.1.card = v ∧ z.2.card = r ∧ Disjoint z.1 z.2 := by
  obtain ⟨h₁, h₂⟩ := mem_sigma.mp hz
  refine ⟨(mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2, ?_⟩
  exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp ((mem_powersetCard.mp h₂).1 hi')).2 hi

private theorem coordinatePairs_card (k v r : ℕ) :
    (coordinatePairs k v r).card = k.choose v * (k - v).choose r := by
  unfold coordinatePairs
  rw [card_sigma]
  have h (A : Finset (Fin k)) (hA : A ∈ (univ : Finset (Fin k)).powersetCard v) :
      ((univ \ A).powersetCard r).card = (k - v).choose r := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin,
      (mem_powersetCard.mp hA).2]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  rfl

private def orbitCoord {k q j : ℕ} (hj : j ≤ q) (hq : 0 < q)
    (z : CoordinatePair k) (i : Fin k) : Fin (q + 1) :=
  if i ∈ z.1 then ⟨j, by omega⟩ else if i ∈ z.2 then ⟨1, by omega⟩ else 0

private theorem orbitCoord_val {k q j : ℕ} (hj : j ≤ q) (hq : 0 < q) {z : CoordinatePair k}
    (hd : Disjoint z.1 z.2) (i : Fin k) :
    (orbitCoord hj hq z i : ℕ) = (if i ∈ z.1 then j else 0) + (if i ∈ z.2 then 1 else 0) := by
  by_cases h₁ : i ∈ z.1
  · simp [orbitCoord, h₁, fun h₂ => disjoint_left.mp hd h₁ h₂]
  · by_cases h₂ : i ∈ z.2 <;> simp [orbitCoord, h₁, h₂]

private def orbitOfPair {k q j : ℕ} (hj : j ≤ q) (hq : 0 < q)
    (z : ↑(coordinatePairs k (q / j) (q % j))) : WitnessPattern k q := by
  refine ⟨orbitCoord hj hq z.val, ?_⟩
  obtain ⟨hA, hB, hd⟩ := coordinatePairs_spec z.prop
  simp_rw [orbitCoord_val hj hq hd, sum_add_distrib, ← sum_filter]
  have hfil (A : Finset (Fin k)) : (univ.filter (· ∈ A)) = A := by ext i; simp
  rw [hfil, hfil, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hA, hB, mul_one]
  simpa [Nat.mul_comm] using Nat.div_add_mod q j

private theorem orbitCoord_eq_high {k q j : ℕ} (hj : j ≤ q) (hj₀ : 0 < j) (hq : 0 < q)
    (z : ↑(coordinatePairs k (q / j) (q % j))) (i : Fin k) :
    (orbitCoord hj hq z.val i : ℕ) = j ↔ i ∈ z.val.1 := by
  by_cases ha : i ∈ z.val.1
  · simp [orbitCoord, ha]
  by_cases hb : i ∈ z.val.2
  · have hj₁ : j ≠ 1 := by
      intro he
      have hr : q % j = 0 := by rw [he, Nat.mod_one]
      have hcard := (coordinatePairs_spec z.prop).2.1.trans hr
      simp [card_eq_zero.mp hcard] at hb
    simp [orbitCoord, ha, hb, Ne.symm hj₁]
  · simp [orbitCoord, ha, hb, (Nat.ne_of_lt hj₀)]

private theorem orbitCoord_eq_low {k q j : ℕ} (hj : j ≤ q) (hq : 0 < q)
    (z : ↑(coordinatePairs k (q / j) (q % j))) (i : Fin k) :
    (i ∉ z.val.1 ∧ (orbitCoord hj hq z.val i : ℕ) = 1) ↔ i ∈ z.val.2 := by
  by_cases ha : i ∈ z.val.1
  · have hb : i ∉ z.val.2 := disjoint_left.mp (coordinatePairs_spec z.prop).2.2 ha
    simp [ha, hb]
  · by_cases hb : i ∈ z.val.2 <;> simp [orbitCoord, ha, hb]

private theorem orbitOfPair_injective {k q j : ℕ} (hj : j ≤ q) (hj₀ : 0 < j) (hq : 0 < q) :
    Function.Injective (orbitOfPair (k := k) hj hq) := by
  intro z z' h
  have he (i : Fin k) : (orbitCoord hj hq z.val i : ℕ) = (orbitCoord hj hq z'.val i : ℕ) :=
    congrArg (fun c : WitnessPattern k q => (c.val i : ℕ)) h
  have hA : z.val.1 = z'.val.1 := by
    ext i
    rw [← orbitCoord_eq_high hj hj₀ hq, ← orbitCoord_eq_high hj hj₀ hq, he]
  have hB : z.val.2 = z'.val.2 := by
    ext i
    rw [← orbitCoord_eq_low hj hq, ← orbitCoord_eq_low hj hq, he, hA]
  exact Subtype.ext (Sigma.ext hA (heq_of_eq hB))

private theorem orbitOfPair_mem {k q j : ℕ} (hj : j ≤ q) (hj₀ : 0 < j) (hq : 0 < q)
    (z : ↑(coordinatePairs k (q / j) (q % j))) : orbitOfPair hj hq z ∈ patternOrbit k q j := by
  rw [mem_patternOrbit]
  constructor
  · intro i
    change (orbitCoord hj hq z.val i : ℕ) ≤ 1 ∨ (orbitCoord hj hq z.val i : ℕ) = j
    by_cases ha : i ∈ z.val.1
    · exact Or.inr ((orbitCoord_eq_high hj hj₀ hq z i).mpr ha)
    · by_cases hb : i ∈ z.val.2 <;> simp [orbitCoord, ha, hb]
  · have he : (univ.filter fun i : Fin k => ((orbitOfPair hj hq z).val i : ℕ) = j) = z.val.1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact orbitCoord_eq_high hj hj₀ hq z i
    rw [patternCount, he]
    exact (coordinatePairs_spec z.prop).1

/-- A binomial-product lower bound for each feasible orbit size. -/
theorem patternOrbit_card_lower {k q j : ℕ} (hj : j ∈ Icc 1 q) :
    k.choose (q / j) * (k - q / j).choose (q % j) ≤ (patternOrbit k q j).card := by
  have hq : 0 < q := (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  let G := (coordinatePairs k (q / j) (q % j)).attach.image
    (orbitOfPair (mem_Icc.mp hj).2 hq)
  have hsub : G ⊆ patternOrbit k q j := by
    intro c hc
    obtain ⟨z, _, rfl⟩ := mem_image.mp hc
    exact orbitOfPair_mem (mem_Icc.mp hj).2 (mem_Icc.mp hj).1 hq z
  have hG : G.card = k.choose (q / j) * (k - q / j).choose (q % j) := by
    dsimp only [G]
    rw [card_image_of_injOn (orbitOfPair_injective (mem_Icc.mp hj).2 (mem_Icc.mp hj).1 hq).injOn,
      card_attach, coordinatePairs_card]
  exact hG.symm.le.trans (card_le_card hsub)

/-- Each feasible orbit is nonempty once the gap can fit in the coordinates. -/
theorem patternOrbit_nonempty {k q j : ℕ} (hqk : q ≤ k) (hj : j ∈ Icc 1 q) :
    (patternOrbit k q j).Nonempty := by
  apply card_pos.mp
  apply lt_of_lt_of_le ?_ (patternOrbit_card_lower hj)
  have hv : q / j ≤ q := Nat.div_le_self _ _
  have hr : q / j + q % j ≤ q := by
    have := Nat.div_add_mod q j
    have h := Nat.mul_le_mul_right (q / j) (mem_Icc.mp hj).1
    omega
  exact Nat.mul_pos (Nat.choose_pos (hv.trans hqk)) (Nat.choose_pos (by omega))

end Problem34
