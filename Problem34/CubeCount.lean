module

public import Problem34.Kernels
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Exact deletion counts for pairs and cubes

For nontrivial complementary kernel classes, delete the class with the larger kernel. Each
deleted number has a distinct partner in the smaller class, using the same cube factor.
The cube class must be deleted completely with repetitions, and may retain one cube when
the factors must be distinct.
-/

namespace Problem34

noncomputable section

/-- The complementary kernel is trivial precisely for a cube. -/
private theorem complementKernel_eq_one_iff {a : ℕ} (ha : a ≠ 0) :
    complementKernel 3 a = 1 ↔ powerKernel 3 a = 1 := by
  have h := (exists_mul_eq_pow_iff_kernel (d := 3) (b := 1) (by decide) ha one_ne_zero).symm
  simp only [powerKernel_one, eq_comm (a := (1 : ℕ)), mul_one] at h
  exact h.trans (exists_pow_iff_powerKernel_eq_one (by decide) ha)

/-- A valid deletion must hit every permitted pair of complementary kernels. -/
private theorem hits_pair {kind : TupleKind} {n x y : ℕ} {D : Finset ℕ}
    (hD : IsDeletion kind 2 3 n D) (hx : x ∈ Finset.Icc 1 n) (hy : y ∈ Finset.Icc 1 n)
    (hk : powerKernel 3 y = complementKernel 3 x)
    (hkind : kind = .distinct → x ≠ y) : x ∈ D ∨ y ∈ D := by
  have hpos {z : ℕ} (hz : z ∈ Finset.Icc 1 n) : z ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hz).1
  have hpow := (exists_mul_eq_pow_iff_kernel (by decide) (hpos hx) (hpos hy)).mpr hk
  have hbad : Forbidden kind 3 ![x, y] := by
    refine ⟨?_, ?_⟩
    · simpa [Fin.prod_univ_two] using hpow
    · cases kind with
      | distinct =>
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hkind rfl, Ne.symm (hkind rfl)]
      | repeated => trivial
  obtain ⟨j, hj⟩ := (isDeletion_iff_hits hD.1).mp hD ![x, y]
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩) hbad
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr hj

/-- The class of positive cubes in `[1,n]`. -/
def cubeClass (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun a => powerKernel 3 a = 1

/-- For each complementary pair, take the class with the larger kernel in `[1,n]`. -/
def cubeLargerSide (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun a => complementKernel 3 a < powerKernel 3 a

private def cubeDeletionSet (kind : TupleKind) (n : ℕ) : Finset ℕ :=
  cubeLargerSide n ∪
    match kind with
    | .distinct => (cubeClass n).erase 1
    | .repeated => cubeClass n

/-- Membership of the cube class. -/
theorem mem_cubeClass {n a : ℕ} :
    a ∈ cubeClass n ↔ a ∈ Finset.Icc 1 n ∧ powerKernel 3 a = 1 := by
  classical
  exact Finset.mem_filter

/-- Membership on the larger-kernel side. -/
private theorem mem_cubeLargerSide {n a : ℕ} :
    a ∈ cubeLargerSide n ↔ a ∈ Finset.Icc 1 n ∧ complementKernel 3 a < powerKernel 3 a := by
  classical
  exact Finset.mem_filter

/-- In the distinct version, one is the only cube retained. -/
private theorem mem_cubeDeletionSet {kind : TupleKind} {n a : ℕ} :
    a ∈ cubeDeletionSet kind n ↔ a ∈ Finset.Icc 1 n ∧
      (complementKernel 3 a < powerKernel 3 a ∨
      powerKernel 3 a = 1 ∧ (kind = .distinct → a ≠ 1)) := by
  cases kind <;>
    simp [cubeDeletionSet, mem_cubeClass, mem_cubeLargerSide, Finset.mem_erase] <;> tauto

/-- The proposed set hits every forbidden pair. -/
private theorem isDeletion_cubeDeletionSet (kind : TupleKind) (n : ℕ) :
    IsDeletion kind 2 3 n (cubeDeletionSet kind n) := by
  refine (isDeletion_iff_hits (fun _ ha => (mem_cubeDeletionSet.mp ha).1)).mpr ?_
  intro a ha hbad
  have hpos (j : Fin 2) : a j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (ha j)).1
  have hpow : ∃ t : ℕ, a 0 * a 1 = t ^ 3 := by
    simpa only [Fin.prod_univ_two] using hbad.1
  have h₁ := (exists_mul_eq_pow_iff_kernel (by decide) (hpos 0) (hpos 1)).mp hpow
  rw [mul_comm] at hpow
  have h₀ := (exists_mul_eq_pow_iff_kernel (by decide) (hpos 1) (hpos 0)).mp hpow
  rcases lt_trichotomy (powerKernel 3 (a 0)) (powerKernel 3 (a 1)) with hlt | heq | hgt
  · exact ⟨1, mem_cubeDeletionSet.mpr ⟨ha 1, Or.inl (h₀ ▸ hlt)⟩⟩
  · have hc₀ := (cubeKernel_eq_complement_iff (a 0)).mp (heq.trans h₁)
    have hc₁ := heq.symm.trans hc₀
    by_cases h : a 0 = 1
    · cases kind with
      | repeated => exact ⟨0, mem_cubeDeletionSet.mpr ⟨ha 0, Or.inr ⟨hc₀, by simp⟩⟩⟩
      | distinct =>
        have hne : a 1 ≠ 1 := by
          intro h'
          have hinj : Function.Injective a := hbad.2
          exact (by decide : (0 : Fin 2) ≠ 1) (hinj (h.trans h'.symm))
        exact ⟨1, mem_cubeDeletionSet.mpr ⟨ha 1, Or.inr ⟨hc₁, fun _ => hne⟩⟩⟩
    · exact ⟨0, mem_cubeDeletionSet.mpr ⟨ha 0, Or.inr ⟨hc₀, fun _ => h⟩⟩⟩
  · exact ⟨0, mem_cubeDeletionSet.mpr ⟨ha 0, Or.inl (h₁ ▸ hgt)⟩⟩

private def cubePartner (a : ℕ) : ℕ := complementKernel 3 a * Nat.floorRoot 3 a ^ 3

/-- A partner of a positive integer is positive. -/
private theorem cubePartner_ne_zero {a : ℕ} (ha : a ≠ 0) : cubePartner a ≠ 0 :=
  mul_ne_zero (complementKernel_ne_zero _ _)
    (pow_ne_zero _ (Nat.floorRoot_ne_zero.mpr ⟨by decide, ha⟩))

/-- The partner belongs to the complementary class. -/
private theorem powerKernel_cubePartner {a : ℕ} (ha : a ≠ 0) :
    powerKernel 3 (cubePartner a) = complementKernel 3 a := by
  rw [cubePartner, powerKernel_mul_pow (complementKernel_ne_zero _ _)
    (Nat.floorRoot_ne_zero.mpr ⟨by decide, ha⟩), powerKernel_complementKernel]

/-- The complementary class of a partner is the original class. -/
private theorem complementKernel_cubePartner {a : ℕ} (ha : a ≠ 0) :
    complementKernel 3 (cubePartner a) = powerKernel 3 a :=
  (complementKernel_eq_of_powerKernel_eq ((powerKernel_cubePartner ha).trans
    (powerKernel_complementKernel _ _).symm)).trans
    (complementKernel_complementKernel (by decide) ha)

/-- Partnering twice recovers the original number. -/
private theorem cubePartner_cubePartner {a : ℕ} (ha : a ≠ 0) :
    cubePartner (cubePartner a) = a := by
  have hr : Nat.floorRoot 3 (cubePartner a) = Nat.floorRoot 3 a :=
    floorRoot_mul_pow_of_powerKernel_eq (by decide) (complementKernel_ne_zero _ _)
      (Nat.floorRoot_ne_zero.mpr ⟨by decide, ha⟩) (powerKernel_complementKernel _ _)
  rw [cubePartner, complementKernel_cubePartner ha, hr]
  exact (eq_powerKernel_mul_floorRoot_pow (by decide) ha).symm

/-- Partners from the larger-kernel side are still in range. -/
private theorem cubePartner_mem_of_mem_largerSide {n a : ℕ} (ha : a ∈ cubeLargerSide n) :
    cubePartner a ∈ Finset.Icc 1 n := by
  obtain ⟨hmem, hlt⟩ := mem_cubeLargerSide.mp ha
  obtain ⟨ha₁, haₙ⟩ := Finset.mem_Icc.mp hmem
  have ha₀ : a ≠ 0 := by omega
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (cubePartner_ne_zero ha₀), ?_⟩
  apply le_trans _ haₙ
  rw [cubePartner]
  conv_rhs => rw [eq_powerKernel_mul_floorRoot_pow (by decide : (3 : ℕ) ≠ 0) ha₀]
  exact Nat.mul_le_mul_right _ hlt.le

/-- The partner lies outside the proposed deletion set and is never one. -/
private theorem cubePartner_outside {kind : TupleKind} {n a : ℕ}
    (ha : a ∈ cubeLargerSide n) :
    cubePartner a ∉ cubeDeletionSet kind n ∧ cubePartner a ≠ 1 := by
  obtain ⟨hmem, hlt⟩ := mem_cubeLargerSide.mp ha
  have ha₀ : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hmem).1
  have hnc : powerKernel 3 (cubePartner a) ≠ 1 := by
    rw [powerKernel_cubePartner ha₀, ne_eq, complementKernel_eq_one_iff ha₀]
    exact fun h => hlt.ne ((cubeKernel_eq_complement_iff a).mpr h).symm
  refine ⟨fun h => ?_, fun h => hnc (by rw [h, powerKernel_one])⟩
  have hrev := (mem_cubeDeletionSet.mp h).2.resolve_right (fun h => hnc h.1)
  rw [powerKernel_cubePartner ha₀, complementKernel_cubePartner ha₀] at hrev
  exact hlt.not_ge hrev.le

/-- Pair each proposed deletion missing from D with a different extra deletion in D. -/
private theorem card_cubeDeletionSet_le {kind : TupleKind} {n : ℕ} {D : Finset ℕ}
    (hD : IsDeletion kind 2 3 n D) : (cubeDeletionSet kind n).card ≤ D.card := by
  classical
  let f (x : ℕ) := if x ∈ cubeLargerSide n then cubePartner x else 1
  have hmem {x : ℕ} (hx : x ∈ cubeDeletionSet kind n \ D) : x ∈ Finset.Icc 1 n :=
    (mem_cubeDeletionSet.mp (Finset.mem_sdiff.mp hx).1).1
  have hpos {x : ℕ} (hx : x ∈ cubeDeletionSet kind n \ D) : x ≠ 0 :=
    Nat.ne_of_gt (Finset.mem_Icc.mp (hmem hx)).1
  have hcube {x : ℕ} (hx : x ∈ cubeDeletionSet kind n \ D) (hxl : x ∉ cubeLargerSide n) :
      powerKernel 3 x = 1 ∧ (kind = .distinct → x ≠ 1) :=
    (mem_cubeDeletionSet.mp (Finset.mem_sdiff.mp hx).1).2.resolve_left
      fun hl => hxl (mem_cubeLargerSide.mpr ⟨hmem hx, hl⟩)
  apply Finset.card_sdiff_le_card_sdiff_iff.mp
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    have hxd := (Finset.mem_sdiff.mp hx).2
    by_cases hxl : x ∈ cubeLargerSide n
    · rw [show f x = cubePartner x from if_pos hxl]
      refine Finset.mem_sdiff.mpr ⟨?_, (cubePartner_outside hxl).1⟩
      refine (hits_pair hD (hmem hx) (cubePartner_mem_of_mem_largerSide hxl)
        (powerKernel_cubePartner (hpos hx)) ?_).resolve_left hxd
      intro _ heq
      exact (mem_cubeLargerSide.mp hxl).2.ne (by rw [← powerKernel_cubePartner (hpos hx), ← heq])
    · obtain ⟨hc, hne⟩ := hcube hx hxl
      have hcomp := (complementKernel_eq_one_iff (hpos hx)).mpr hc
      cases kind with
      | distinct =>
        obtain ⟨h₁, hn⟩ := Finset.mem_Icc.mp (hmem hx)
        have h1 := hits_pair hD (hmem hx) (Finset.mem_Icc.mpr ⟨le_refl 1, h₁.trans hn⟩)
          ((powerKernel_one 3).trans hcomp.symm) hne
        rw [show f x = 1 from if_neg hxl]
        refine Finset.mem_sdiff.mpr ⟨h1.resolve_left hxd, ?_⟩
        have hc₁ := (complementKernel_eq_one_iff one_ne_zero).mpr (powerKernel_one 3)
        simp [mem_cubeDeletionSet, hc₁]
      | repeated =>
        have hp := hits_pair hD (hmem hx) (hmem hx) (hc.trans hcomp.symm) (by simp)
        exact (hxd (hp.elim id id)).elim
  · intro x hx y hy heq
    dsimp [f] at heq
    split_ifs at heq with hxl hyl hyl
    · simpa only [cubePartner_cubePartner (hpos hx), cubePartner_cubePartner (hpos hy)] using
        congrArg cubePartner heq
    · exact ((cubePartner_outside (kind := kind) hxl).2 heq).elim
    · exact ((cubePartner_outside (kind := kind) hyl).2 heq.symm).elim
    · by_contra hne
      have hc := (complementKernel_eq_one_iff (hpos hx)).mpr (hcube hx hxl).1
      have hp := hits_pair hD (hmem hx) (hmem hy) ((hcube hy hyl).1.trans hc.symm) (fun _ => hne)
      exact (Finset.mem_sdiff.mp hy).2 (hp.resolve_left (Finset.mem_sdiff.mp hx).2)

/-- The two classes have no common member. -/
private theorem cubeLargerSide_disjoint_cubeClass (n : ℕ) :
    Disjoint (cubeLargerSide n) (cubeClass n) := by
  rw [Finset.disjoint_left]
  intro a hl hc
  have hlt := (mem_cubeLargerSide.mp hl).2
  have hone := (mem_cubeClass.mp hc).2
  have hpos := Nat.pos_of_ne_zero (complementKernel_ne_zero 3 a)
  omega

/-- Add the disjoint contributions, allowing the empty interval. -/
private theorem cubeDeletionSet_card {kind : TupleKind} {n : ℕ} :
    (cubeDeletionSet kind n).card = (cubeLargerSide n).card +
      match kind with
      | .distinct => (cubeClass n).card - 1
      | .repeated => (cubeClass n).card := by
  cases kind with
  | repeated => exact Finset.card_union_of_disjoint (cubeLargerSide_disjoint_cubeClass n)
  | distinct =>
    have hd := (cubeLargerSide_disjoint_cubeClass n).mono_right (Finset.erase_subset 1 _)
    rw [cubeDeletionSet, Finset.card_union_of_disjoint hd]
    by_cases hn : n = 0
    · subst n
      simp [cubeClass]
    · have h1 : 1 ∈ cubeClass n := mem_cubeClass.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩, by simp⟩
      rw [Finset.card_erase_of_mem h1]

/-- For both variants, the pair-and-cube deletion count is a sum of two explicit class counts. -/
theorem deletionCount_pair_cube (kind : TupleKind) (n : ℕ) :
    deletionCount kind 2 3 n (by decide) = (cubeLargerSide n).card +
      match kind with
      | .distinct => (cubeClass n).card - 1
      | .repeated => (cubeClass n).card := by
  trans (cubeDeletionSet kind n).card
  · apply le_antisymm (deletionCount_le (by decide) (isDeletion_cubeDeletionSet kind n))
    obtain ⟨D, hD, hcard⟩ := deletionCount_spec kind 2 3 n (by decide)
    exact hcard ▸ card_cubeDeletionSet_le hD
  · cases kind <;> exact cubeDeletionSet_card

end

end Problem34
