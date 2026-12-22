module

public import Problem34.PatternGroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The largest maximiser of the permutation score

The cardinality inequality and the dimension formula make the positive score
multiplicatively supermodular. The set of maximisers is therefore closed under
sums. Its element of largest dimension contains all the others.
-/

namespace Problem34
open Module Real
variable {S E : Type*} [Finite S] [AddCommGroup E] [Module ℝ E]

/-- Permutations preserving classes, with one exponential penalty per dimension. -/
noncomputable def patternScore (c : S → E) (R : ℝ) (V : Submodule ℝ E) :=
  (Nat.card (patternGroup c V) : ℝ) * exp (-R * finrank ℝ V)

/-- Every pattern group contains the identity. -/
theorem patternScore_pos (c : S → E) (R : ℝ) (V : Submodule ℝ E) :
    0 < patternScore c R V :=
  mul_pos (Nat.cast_pos.mpr Nat.card_pos) (exp_pos _)

variable [FiniteDimensional ℝ E]

/-- The dimension penalties cancel in the subgroup inequality. -/
theorem patternScore_mul_le (c : S → E) (R : ℝ) (U V : Submodule ℝ E) :
    patternScore c R U * patternScore c R V ≤
      patternScore c R (U ⊔ V) * patternScore c R (U ⊓ V) := by
  unfold patternScore
  rw [mul_mul_mul_comm, mul_mul_mul_comm (↑(Nat.card (patternGroup c (U ⊔ V))) : ℝ),
    ← exp_add, ← exp_add, ← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add,
    Submodule.finrank_sup_add_finrank_inf_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast patternGroup_card_mul_le c U V)
    (exp_pos _).le

/-- A finite nonempty set of values attains its maximum. -/
private theorem max_image {α β : Type*} [LinearOrder β] (f : α → β) (s : Set α)
    (hs : s.Nonempty) (hf : (f '' s).Finite) : ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  obtain ⟨x, hx, h⟩ := hf.exists_maximalFor' f _ hs
  exact ⟨x, hx, fun _ hy => le_of_not_gt fun ht => ht.not_ge (h hy ht.le)⟩

/-- There is a maximising subspace inside W containing every other maximiser. -/
theorem exists_largest_patternScore (c : S → E) (R : ℝ) (W : Submodule ℝ E) :
    ∃ U ≤ W, (∀ V ≤ W, patternScore c R V ≤ patternScore c R U) ∧
      ∀ V ≤ W, patternScore c R U ≤ patternScore c R V → V ≤ U := by
  let F := patternScore c R
  let d := fun V : Submodule ℝ E => finrank ℝ V
  have hfin : (F '' Set.Iic W).Finite := by
    let f : ℕ × ℕ → ℝ := fun z => z.1 * exp (-R * z.2)
    apply (((Set.finite_Iic (Nat.card (Equiv.Perm S))).prod
      (Set.finite_Iic (finrank ℝ E))).image f).subset
    rintro _ ⟨V, _, rfl⟩
    exact ⟨(Nat.card (patternGroup c V), d V),
      ⟨Nat.card_le_card_of_injective Subtype.val Subtype.val_injective, V.finrank_le⟩, rfl⟩
  obtain ⟨U₀, h₀, hmax⟩ := max_image F (Set.Iic W) ⟨W, Set.mem_Iic.mpr le_rfl⟩ hfin
  let A := {V | V ≤ W ∧ F U₀ ≤ F V}
  have hdim : (d '' A).Finite := by
    apply (Set.finite_Iic (finrank ℝ E)).subset
    rintro _ ⟨V, _, rfl⟩
    exact V.finrank_le
  obtain ⟨U, ⟨hu, he⟩, hd⟩ := max_image d A ⟨U₀, h₀, le_rfl⟩ hdim
  have hbig (V : Submodule ℝ E) (hv : V ≤ W) : F V ≤ F U := (hmax V hv).trans he
  refine ⟨U, hu, hbig, fun V hv h => ?_⟩
  have hsup : F U ≤ F (U ⊔ V) := by
    apply le_of_mul_le_mul_right _ (patternScore_pos c R V)
    exact (patternScore_mul_le c R U V).trans
      (mul_le_mul_of_nonneg_left ((hbig _ (inf_le_left.trans hu)).trans h)
        (patternScore_pos c R _).le)
  have heq : U = U ⊔ V :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (hd _ ⟨sup_le hu hv, he.trans hsup⟩)
  exact le_sup_right.trans heq.ge

end Problem34
