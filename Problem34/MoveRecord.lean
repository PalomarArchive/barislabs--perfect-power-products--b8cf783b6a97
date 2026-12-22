module

public import Problem34.CodeCount
public import Problem34.PrimeBlock

@[expose] public section

/-!
# Recording the movement of a block permutation

A record lists only the block, original slot and destination slot at a set of
independent displacements. The recorded triples determine a space for each
block. Every permutation giving this record must preserve the corresponding
classes. The sum of the dimensions is at most the total recorded height.
-/

open Finset Submodule Module
namespace Problem34
noncomputable section
open scoped Classical
variable {S : Type*} {m k : ℕ}

/-- A permutation of the labels in each of m blocks. -/
abbrev Relabelling (m : ℕ) (S : Type*) := Fin m → Equiv.Perm S

/-- Displacement of the slot at a given position. -/
def displacement (c : S → Fin k → ℝ) (σ : Relabelling m S) (x : Fin m × S) :=
  c (σ x.1 x.2) - c x.2

/-- A set of recorded triples, with destinations added to the selected positions. -/
def moveCode (σ : Relabelling m S) (I : Finset (Fin m × S)) :=
  I.image fun x => (x.1, x.2, σ x.1 x.2)

/-- The subspace determined by moves from this or any higher block. -/
def moveSpace (c : S → Fin k → ℝ) (T : Finset (Fin m × S × S)) (b : Fin m) :=
  span ℝ ((fun t : Fin m × S × S => c t.2.2 - c t.2.1) ''
    (↑(T.filter fun t => b.val ≤ t.1.val) : Set (Fin m × S × S)))

/-- The logarithmic height loss of a set of positions. -/
def moveHeight (I : Finset (Fin m × S)) := ∑ x ∈ I, (x.1.val + 1)

/-- A record spans the right displacement in every block and uses independent moves. -/
def IsMoveRecord (c : S → Fin k → ℝ) (σ : Relabelling m S) (I : Finset (Fin m × S)) :=
  I.card ≤ k ∧ LinearIndepOn ℝ (displacement c σ) I ∧
    ∀ b : Fin m, σ b ∈ patternGroup c (moveSpace c (moveCode σ I) b)

/-- Adding the destination labels encodes precisely the original record span. -/
private theorem moveSpace_eq (c : S → Fin k → ℝ) (σ : Relabelling m S)
    (I : Finset (Fin m × S)) (b : Fin m) :
    moveSpace c (moveCode σ I) b =
      recordSpace (displacement c σ) (fun x => x.1.val) I b.val := by
  unfold moveSpace recordSpace moveCode
  rw [filter_image, coe_image, Set.image_image]
  rfl

/-- Greedy descent supplies a record of at most k moves. -/
theorem exists_moveRecord [Fintype S] (c : S → Fin k → ℝ) (σ : Relabelling m S) :
    ∃ I, IsMoveRecord c σ I := by
  obtain ⟨I, hcard, hlin, hs⟩ := exists_records (displacement c σ) (fun x => x.1.val)
  rw [finrank_pi, Fintype.card_fin] at hcard
  refine ⟨I, hcard, hlin, fun b => ?_⟩
  rw [moveSpace_eq]
  exact fun s => hs (b, s)

/-- The record height dominates the total dimension cost. -/
theorem moveSpace_dimension_le (c : S → Fin k → ℝ) (σ : Relabelling m S)
    (I : Finset (Fin m × S)) :
    ∑ b, finrank ℝ (moveSpace c (moveCode σ I) b) ≤ moveHeight I := by
  rw [funext (moveSpace_eq c σ I)]
  exact recordSpace_finrank_sum_le (displacement c σ) (fun x => x.1.val) I m

/-- All recorded spaces stay inside the fixed-row space. -/
theorem moveSpace_le_rowSpace {c : S → Fin k → ℝ} {σ : Relabelling m S} {i : Fin k}
    (h : ∀ x, displacement c σ x ∈ rowSpace i)
    (I : Finset (Fin m × S)) (b : Fin m) : moveSpace c (moveCode σ I) b ≤ rowSpace i := by
  rw [moveSpace_eq, recordSpace, span_le]
  rintro _ ⟨x, _, rfl⟩
  exact h x

end
end Problem34
