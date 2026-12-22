module

public import Problem34.BalanceAlign
public import Problem34.BalanceBlocks
public import Problem34.Overlap

@[expose] public section

/-!
# Encoding the labels in a single row fibre

The permutation of the small primes preserves the block number. Undo the coordinate
permutation on the target slots to get compatible moves. The two permutations recover
the entire label, including the indices of repeated patterns.
-/

namespace Problem34

open Finset Real
open scoped BigOperators Classical

noncomputable section

variable {S : Type*} {m k q : ℕ}

private def restrictBlock (s : Equiv.Perm (Fin m × S)) (hs : ∀ x, (s x).1 = x.1)
    (b : Fin m) : Equiv.Perm S where
  toFun x := (s (b, x)).2
  invFun x := (s.symm (b, x)).2
  left_inv x := by
    have h : (b, (s (b, x)).2) = s (b, x) := Prod.ext (hs (b, x)).symm rfl
    change (s.symm (b, (s (b, x)).2)).2 = x
    rw [h, Equiv.symm_apply_apply]
  right_inv x := by
    have h₁ := hs (s.symm (b, x))
    rw [Equiv.apply_symm_apply] at h₁
    have h : (b, (s.symm (b, x)).2) = s.symm (b, x) := Prod.ext h₁ rfl
    change (s (b, (s.symm (b, x)).2)).2 = x
    rw [h, Equiv.apply_symm_apply]

private theorem sum_slotVector_eq (copies : WitnessPattern k q → ℕ) (s : PatternSlot copies) :
    ∑ j, slotVector copies s j = (q : ℝ) := by
  unfold slotVector
  exact_mod_cast s.1.prop

private theorem block_collision_encoding {copies : WitnessPattern k q → ℕ} {N : ℕ}
    {A : Finset (Fin m × PatternSlot copies → ℕ)} (hN : 81 ≤ N) (hq : 0 < q)
    (hsym : ∀ f : Equiv.Perm (Fin k), ∀ c, copies (patternPerm f c) = copies c)
    (hA : ∀ p ∈ A, Function.Injective p ∧ (∀ x, (p x).Prime) ∧
      (∏ x, (p x : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hblocks : ∀ p ∈ A, ∀ r ∈ A, ∀ x y, p x = r y → x.1 = y.1)
    {e r : BlockConstruction m copies} (he : e ∈ blockConstructions copies N A)
    (hr : r ∈ blockConstructions copies N A) {i : Fin k}
    (hrow : blockTuple copies e i = blockTuple copies r i) :
    ∃ f : Equiv.Perm (Fin k), ∃ τ : Relabelling m (PatternSlot copies),
      τ ∈ compatibleMoves (slotVector copies) i ((k + q : ℝ) * log 8) e.1 ∧
      (∀ j, r.2 j = e.2 (f.symm j)) ∧
      ∀ b x, r.1 (b, x) = e.1 (b, (τ b).symm ((slotPerm copies hsym f).symm x)) := by
  classical
  obtain ⟨heA, heC⟩ := mem_blockConstructions.mp he
  obtain ⟨hrA, hrC⟩ := mem_blockConstructions.mp hr
  obtain ⟨hein, heprime, heprod⟩ := hA e.1 heA
  obtain ⟨hrin, hrprime, hrprod⟩ := hA r.1 hrA
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have helarge (j : Fin k) : (e.2 j).Prime :=
    ((mem_balancingPrimes (balanceScale_pos q (blockPattern copies) e.1 N j).le).mp
      ((mem_balanceChoices.mp heC).1 j)).1
  have hrlarge (j : Fin k) : (r.2 j).Prime :=
    ((mem_balancingPrimes (balanceScale_pos q (blockPattern copies) r.1 N j).le).mp
      ((mem_balanceChoices.mp hrC).1 j)).1
  obtain ⟨hecut, hecut'⟩ :=
    balanceChoices_separation hN hq heprime (blockPattern_sum copies) heprod heC
  obtain ⟨hrcut, hrcut'⟩ :=
    balanceChoices_separation hN hq hrprime (blockPattern_sum copies) hrprod hrC
  have hespec := (blockTuple_spec hN hq he heprime heprod).2.2
  have hrspec := (blockTuple_spec hN hq hr hrprime hrprod).2.2
  obtain ⟨f, s, hfix, hlarge, hsmall, hcoord, hlog⟩ := balancedTuple_align_of_row_eq
    hN₀ hq heprime hrprime helarge hrlarge hein hrin (mem_balanceChoices.mp heC).2
    (mem_balanceChoices.mp hrC).2 hecut hrcut hecut' hrcut' hespec hrspec hrow
  have hs (x : Fin m × PatternSlot copies) : (s x).1 = x.1 :=
    (hblocks e.1 heA r.1 hrA x (s x) (hsmall x)).symm
  let g := slotPerm copies hsym f
  let τ (b : Fin m) := (restrictBlock s hs b).trans g.symm
  have hτ (x : Fin m × PatternSlot copies) : s x = (x.1, g (τ x.1 x.2)) := by
    refine Prod.ext (hs x) ?_
    change (s x).2 = g (g.symm ((s (x.1, x.2)).2))
    simp
  have halign (x : Fin m × PatternSlot copies) (j : Fin k) :
      slotVector copies (τ x.1 x.2) j = (blockPattern copies (s x) (f j) : ℝ) := by
    have h := slotPerm_apply copies hsym f (τ x.1 x.2) j
    rw [hτ x]
    exact h.symm
  refine ⟨f, τ, ?_, ?_, ?_⟩
  · simp only [compatibleMoves, mem_filter, mem_univ, true_and]
    constructor
    · intro x
      change (slotVector copies (τ x.1 x.2) i - slotVector copies x.2 i = 0) ∧
        (∑ j, (slotVector copies (τ x.1 x.2) j - slotVector copies x.2 j)) = 0
      refine ⟨?_, ?_⟩
      · rw [halign, hfix, ← hcoord x]
        exact sub_self _
      · rw [sum_sub_distrib, sum_slotVector_eq, sum_slotVector_eq, sub_self]
    · intro j
      unfold displacement
      simp only [Pi.sub_apply]
      simp_rw [halign, mul_comm (log (_ : ℝ))]
      exact hlog j
  · intro j
    simpa only [Equiv.apply_symm_apply] using (hlarge (f.symm j)).symm
  · intro b x
    let y := (τ b).symm (g.symm x)
    have h := (hsmall (b, y)).symm
    rw [hτ (b, y)] at h
    simpa only [y, Prod.fst, Prod.snd, Equiv.apply_symm_apply] using h

/-- The number of colliding labels is at most the number of compatible moves times `k!`. -/
theorem card_blockConstructions_row_fibre_le {copies : WitnessPattern k q → ℕ} {N : ℕ}
    {A : Finset (Fin m × PatternSlot copies → ℕ)} (hN : 81 ≤ N) (hq : 0 < q)
    (hsym : ∀ f : Equiv.Perm (Fin k), ∀ c, copies (patternPerm f c) = copies c)
    (hA : ∀ p ∈ A, Function.Injective p ∧ (∀ x, (p x).Prime) ∧
      (∏ x, (p x : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hblocks : ∀ p ∈ A, ∀ r ∈ A, ∀ x y, p x = r y → x.1 = y.1)
    {e : BlockConstruction m copies} (he : e ∈ blockConstructions copies N A) (i : Fin k) :
    ((blockConstructions copies N A).filter fun r =>
      blockTuple copies r i = blockTuple copies e i).card ≤
      Fintype.card (Equiv.Perm (Fin k)) *
        (compatibleMoves (slotVector copies) i ((k + q : ℝ) * log 8) e.1).card := by
  let C := (blockConstructions copies N A).filter fun r =>
    blockTuple copies r i = blockTuple copies e i
  let M := compatibleMoves (slotVector copies) i ((k + q : ℝ) * log 8) e.1
  let D := (univ : Finset (Equiv.Perm (Fin k))) ×ˢ M
  choose f τ hτ hf hp using fun r : {r // r ∈ C} =>
    block_collision_encoding hN hq hsym hA hblocks he
      (mem_filter.mp r.property).1 (mem_filter.mp r.property).2.symm
  let code (r : {r // r ∈ C}) : {y // y ∈ D} := ⟨(f r, τ r), mem_product.mpr ⟨mem_univ _, hτ r⟩⟩
  have hinj : Function.Injective code := by
    intro r r' h
    have hf' : f r = f r' := congrArg (fun x => x.val.1) h
    have hτ' : τ r = τ r' := congrArg (fun x => x.val.2) h
    apply Subtype.ext
    apply Sigma.ext
    · funext x
      obtain ⟨b, x⟩ := x
      rw [hp r, hp r', hf', hτ']
    · apply heq_of_eq
      funext j
      rw [hf r, hf r', hf']
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_coe, D, card_product, card_univ, M, C] using hcard

end

end Problem34
