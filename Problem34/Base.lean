module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The deletion counts in Problem 34

The two versions use the same ambient interval and product equation. The distinct version
only forbids injective tuples. A smallest deletion set exists because the whole interval is
one candidate for every positive tuple length. Upper bounds can be proved by hitting every
forbidden tuple. Disjoint forbidden tuples give lower bounds by choosing a separate deleted
entry from each of them.
-/

namespace Problem34

/-- Whether the forbidden tuples must have distinct entries. -/
inductive TupleKind where
  | distinct
  | repeated

/-- A tuple forbidden by the product equation and the specified distinctness requirement. -/
def Forbidden (kind : TupleKind) (d : ℕ) {k : ℕ} (a : Fin k → ℕ) : Prop :=
  (∃ x : ℕ, ∏ i, a i = x ^ d) ∧
    match kind with
    | .distinct => Function.Injective a
    | .repeated => True

/-- No forbidden tuple takes all its values in `S`. -/
def Avoids (kind : TupleKind) (k d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a : Fin k → ℕ, (∀ i, a i ∈ S) → ¬ Forbidden kind d a

/-- A deletion set lies in `[1,n]` and leaves a set that avoids all forbidden tuples. -/
def IsDeletion (kind : TupleKind) (k d n : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ Finset.Icc 1 n ∧ Avoids kind k d (Finset.Icc 1 n \ D)

theorem exists_deletion (kind : TupleKind) (k d n : ℕ) (hk : 0 < k) :
    ∃ m, ∃ D : Finset ℕ, IsDeletion kind k d n D ∧ D.card = m := by
  refine ⟨(Finset.Icc 1 n).card, Finset.Icc 1 n, ⟨Finset.Subset.refl _, ?_⟩, rfl⟩
  intro a ha _
  simpa using ha ⟨0, hk⟩

/-- The smallest number of deletions that leaves no forbidden tuple in `[1,n]`. -/
noncomputable def deletionCount (kind : TupleKind) (k d n : ℕ) (hk : 0 < k) : ℕ := by
  classical
  exact Nat.find (exists_deletion kind k d n hk)

/-- The minimum deletion count is attained by an actual deletion set. -/
theorem deletionCount_spec (kind : TupleKind) (k d n : ℕ) (hk : 0 < k) :
    ∃ D : Finset ℕ, IsDeletion kind k d n D ∧ D.card = deletionCount kind k d n hk := by
  classical
  exact Nat.find_spec (exists_deletion kind k d n hk)

/-- Any deletion set gives an upper bound on the minimum deletion count. -/
theorem deletionCount_le {kind : TupleKind} {k d n : ℕ} (hk : 0 < k) {D : Finset ℕ}
    (hD : IsDeletion kind k d n D) : deletionCount kind k d n hk ≤ D.card := by
  classical
  exact Nat.find_min' (exists_deletion kind k d n hk) ⟨D, hD, rfl⟩

/-- The minimum count equals `n` minus the largest cardinality of an avoiding set. -/
theorem deletionCount_complement_card (kind : TupleKind) (k d n : ℕ) (hk : 0 < k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ Avoids kind k d S ∧
      deletionCount kind k d n hk = n - S.card ∧
      ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 n → Avoids kind k d T → T.card ≤ S.card := by
  obtain ⟨D, hD, hcard⟩ := deletionCount_spec kind k d n hk
  have hn : (Finset.Icc 1 n).card = n := by simp
  refine ⟨Finset.Icc 1 n \ D, Finset.sdiff_subset, hD.2, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hD.1, hn, ← hcard]
    have hDn := Finset.card_le_card hD.1
    rw [hn] at hDn
    omega
  · intro T hT havoids
    have hdel : IsDeletion kind k d n (Finset.Icc 1 n \ T) := by
      refine ⟨Finset.sdiff_subset, ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self hT]
    have hle := deletionCount_le hk hdel
    have hTn := Finset.card_le_card hT
    rw [Finset.card_sdiff_of_subset hT, hn, ← hcard] at hle
    rw [Finset.card_sdiff_of_subset hD.1, hn]
    rw [hn] at hTn
    omega

/-- A set avoiding tuples with repeated entries also avoids distinct tuples. -/
theorem Avoids.distinct {k d : ℕ} {S : Finset ℕ} (h : Avoids .repeated k d S) :
    Avoids .distinct k d S := by
  intro a ha hbad
  exact h a ha ⟨hbad.1, trivial⟩

/-- Allowing repeated entries can only increase the number of deletions required. -/
theorem deletionCount_distinct_le_repeated {k d n : ℕ} (hk : 0 < k) :
    deletionCount .distinct k d n hk ≤ deletionCount .repeated k d n hk := by
  obtain ⟨D, hD, hcard⟩ := deletionCount_spec .repeated k d n hk
  rw [← hcard]
  exact deletionCount_le hk ⟨hD.1, hD.2.distinct⟩

/-- Ruling out the product equation on a complement gives an upper bound for either version. -/
theorem deletionCount_le_of_no_product (kind : TupleKind) {k d n : ℕ} (hk : 0 < k)
    {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 n)
    (havoid : ∀ a : Fin k → ℕ, (∀ i, a i ∈ Finset.Icc 1 n \ D) →
      ∀ x : ℕ, ∏ i, a i ≠ x ^ d) : deletionCount kind k d n hk ≤ D.card := by
  apply deletionCount_le hk
  refine ⟨hD, fun a ha hbad => ?_⟩
  obtain ⟨x, hx⟩ := hbad.1
  exact havoid a ha x hx

/-- A subset of `[1,n]` is a valid deletion set exactly when it hits every forbidden tuple. -/
theorem isDeletion_iff_hits {kind : TupleKind} {k d n : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Finset.Icc 1 n) :
    IsDeletion kind k d n D ↔
      ∀ a : Fin k → ℕ, (∀ i, a i ∈ Finset.Icc 1 n) → Forbidden kind d a →
        ∃ i, a i ∈ D := by
  constructor
  · intro h a ha hbad
    by_contra! hmiss
    exact h.2 a (fun i => Finset.mem_sdiff.mpr ⟨ha i, hmiss i⟩) hbad
  · intro h
    refine ⟨hD, fun a ha hbad => ?_⟩
    obtain ⟨i, hi⟩ := h a (fun i => (Finset.mem_sdiff.mp (ha i)).1) hbad
    exact (Finset.mem_sdiff.mp (ha i)).2 hi

/-- A set that hits every forbidden tuple bounds the deletion count from above. -/
theorem deletionCount_le_of_hits {kind : TupleKind} {k d n : ℕ} (hk : 0 < k)
    {D : Finset ℕ} (hD : D ⊆ Finset.Icc 1 n)
    (hhit : ∀ a : Fin k → ℕ, (∀ i, a i ∈ Finset.Icc 1 n) → Forbidden kind d a →
      ∃ i, a i ∈ D) : deletionCount kind k d n hk ≤ D.card :=
  deletionCount_le hk ((isDeletion_iff_hits hD).mpr hhit)

/-- Increasing the upper endpoint cannot reduce the number of deletions needed. -/
theorem deletionCount_mono (kind : TupleKind) {k d : ℕ} (hk : 0 < k) :
    Monotone (fun n => deletionCount kind k d n hk) := by
  intro m n hmn
  obtain ⟨D, hD, hcard⟩ := deletionCount_spec kind k d n hk
  change deletionCount kind k d m hk ≤ deletionCount kind k d n hk
  rw [← hcard]
  refine (deletionCount_le_of_hits hk (D := D ∩ Finset.Icc 1 m)
    Finset.inter_subset_right ?_).trans (Finset.card_le_card Finset.inter_subset_left)
  intro a ha hbad
  obtain ⟨i, hi⟩ := (isDeletion_iff_hits hD.1).mp hD a
    (fun j => Finset.Icc_subset_Icc_right hmn (ha j)) hbad
  exact ⟨i, Finset.mem_inter.mpr ⟨hi, ha i⟩⟩

/-- A family of pairwise disjoint forbidden tuples bounds the deletion count from below. -/
theorem deletionCount_ge_of_disjoint {kind : TupleKind} {k d n m : ℕ} (hk : 0 < k)
    (a : Fin m → Fin k → ℕ) (hmem : ∀ j i, a j i ∈ Finset.Icc 1 n)
    (hbad : ∀ j, Forbidden kind d (a j))
    (hdisjoint : ∀ ⦃j j' : Fin m⦄, j ≠ j' → ∀ i i', a j i ≠ a j' i') :
    m ≤ deletionCount kind k d n hk := by
  classical
  obtain ⟨D, hD, hcard⟩ := deletionCount_spec kind k d n hk
  have hhit (j : Fin m) : ∃ i, a j i ∈ D :=
    (isDeletion_iff_hits hD.1).mp hD (a j) (hmem j) (hbad j)
  choose i hi using hhit
  let f (j : Fin m) : {x // x ∈ D} := ⟨a j (i j), hi j⟩
  have hinj : Function.Injective f := fun j j' h => by
    by_contra hne
    exact hdisjoint hne (i j) (i j') (congrArg Subtype.val h)
  simpa [hcard] using Fintype.card_le_of_injective f hinj

end Problem34
