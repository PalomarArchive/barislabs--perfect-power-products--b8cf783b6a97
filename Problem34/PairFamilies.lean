module

public import Problem34.Kernels
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Disjoint pairs for powers of degree at least four

For squarefree, pairwise coprime coordinates `u`, `v`, `p`, the two factors
`u * v^(d-1) * p²` and `v * u^(d-1) * p^(d-2)` have product `(u*v*p)^d`.
Within either side the three multiplicities recover the coordinates.
The order constraint `u<v` separates the sides even when `d=4`.
-/

namespace Problem34

noncomputable section

private def pairValue (d e u v p : ℕ) : ℕ := u * v ^ (d - 1) * p ^ e

/-- The exponents one, d minus one and e recover the three coordinates. -/
private theorem pairValue_coordinates {d e u v p : ℕ}
    (he : 1 < e) (hed : e < d - 1) (hsq : Squarefree (u * v * p)) :
    let a := pairValue d e u v p
    kernelFactor 1 a = u ∧ kernelFactor (d - 1) a = v ∧ kernelFactor e a = p := by
  have huv := left_ne_zero_of_mul hsq.ne_zero
  have hu := left_ne_zero_of_mul huv
  have hv := right_ne_zero_of_mul huv
  have hp := right_ne_zero_of_mul hsq.ne_zero
  let a := pairValue d e u v p
  have hval (q : ℕ) :
      (kernelFactor 1 a).factorization q = u.factorization q ∧
      (kernelFactor (d - 1) a).factorization q = v.factorization q ∧
      (kernelFactor e a).factorization q = p.factorization q := by
    have hsum : u.factorization q + v.factorization q + p.factorization q ≤ 1 := by
      simpa only [Nat.factorization_mul huv hp, Nat.factorization_mul hu hv, Finsupp.add_apply]
        using hsq.natFactorization_le_one q
    have hfac : a.factorization q =
        u.factorization q + (d - 1) * v.factorization q + e * p.factorization q := by
      simp [a, pairValue, Nat.factorization_mul (mul_ne_zero hu (pow_ne_zero _ hv))
        (pow_ne_zero _ hp), Nat.factorization_mul hu (pow_ne_zero _ hv), Nat.factorization_pow]
    rw [factorization_kernelFactor one_ne_zero,
      factorization_kernelFactor (by omega : d - 1 ≠ 0),
      factorization_kernelFactor (by omega : e ≠ 0), hfac]
    have hvq : v.factorization q = 0 ∨ v.factorization q = 1 := by omega
    have hpq : p.factorization q = 0 ∨ p.factorization q = 1 := by omega
    rcases hvq with hvq | hvq <;> rcases hpq with hpq | hpq <;>
      simp only [hvq, hpq, mul_zero, mul_one] <;> split_ifs <;> omega
  exact ⟨Nat.eq_of_factorization_eq (kernelFactor_ne_zero _ _) hu fun q => (hval q).1,
    Nat.eq_of_factorization_eq (kernelFactor_ne_zero _ _) hv fun q => (hval q).2.1,
    Nat.eq_of_factorization_eq (kernelFactor_ne_zero _ _) hp fun q => (hval q).2.2⟩

/-- Within one side the value determines every coordinate. -/
private theorem pairValue_eq_inj {d e u v p u' v' p' : ℕ}
    (he : 1 < e) (hed : e < d - 1)
    (hsq : Squarefree (u * v * p)) (hsq' : Squarefree (u' * v' * p'))
    (h : pairValue d e u v p = pairValue d e u' v' p') :
    u = u' ∧ v = v' ∧ p = p' := by
  obtain ⟨hu, hv, hp⟩ := pairValue_coordinates he hed hsq
  obtain ⟨hu', hv', hp'⟩ := pairValue_coordinates he hed hsq'
  rw [h, hu'] at hu
  rw [h, hv'] at hv
  rw [h, hp'] at hp
  exact ⟨hu.symm, hv.symm, hp.symm⟩

/-- Complementary powers multiply to the required `d`th power. -/
private theorem pairValue_mul_pairValue {d u v p : ℕ} (hd : 4 ≤ d) :
    pairValue d 2 u v p * pairValue d (d - 2) v u p = (u * v * p) ^ d := by
  calc
    _ = (u ^ 1 * u ^ (d - 1)) * (v ^ 1 * v ^ (d - 1)) * (p ^ 2 * p ^ (d - 2)) := by
      unfold pairValue
      simp only [pow_one]
      ac_rfl
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add, mul_pow, mul_pow,
        show 1 + (d - 1) = d by omega, show 2 + (d - 2) = d by omega]

/-- Squarefreeness of the product ensures positivity of every coordinate. -/
private theorem pairValue_pos {d e u v p : ℕ} (hsq : Squarefree (u * v * p)) :
    0 < pairValue d e u v p := by
  have huv := left_ne_zero_of_mul hsq.ne_zero
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.pos_of_ne_zero (left_ne_zero_of_mul huv))
      (pow_pos (Nat.pos_of_ne_zero (right_ne_zero_of_mul huv)) _))
    (pow_pos (Nat.pos_of_ne_zero (right_ne_zero_of_mul hsq.ne_zero)) _)

/-- Each triple in the stated range supplies one disjoint forbidden pair for degree `d ≥ 4`. -/
theorem card_le_deletionCount_pair_of_squarefree {d n : ℕ} (hd : 4 ≤ d)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ x ∈ T, Squarefree (x.1 * x.2.1 * x.2.2) ∧ x.1 < x.2.1 ∧
      x.1 * x.2.1 ^ (d - 1) * x.2.2 ^ 2 ≤ n ∧
      x.2.1 * x.1 ^ (d - 1) * x.2.2 ^ (d - 2) ≤ n) :
    T.card ≤ deletionCount .distinct 2 d n (by decide) := by
  let f : Fin T.card ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let a (x : ℕ × ℕ × ℕ) : Fin 2 → ℕ :=
    ![pairValue d 2 x.1 x.2.1 x.2.2, pairValue d (d - 2) x.2.1 x.1 x.2.2]
  have hswap (u v p : ℕ) : Squarefree (u * v * p) → Squarefree (v * u * p) :=
    fun h => mul_comm u v ▸ h
  have hsep {x y : ℕ × ℕ × ℕ} (hx : x ∈ T) (hy : y ∈ T) : a x 0 ≠ a y 1 := by
    obtain ⟨hsq, hlt, _, _⟩ := hT x hx
    obtain ⟨hsq', hlt', _, _⟩ := hT y hy
    obtain ⟨hu, hv, _⟩ := pairValue_coordinates (d := d) (e := 2) (by omega) (by omega) hsq
    obtain ⟨hu', hv', _⟩ := pairValue_coordinates (d := d) (e := d - 2) (by omega) (by omega)
      (hswap _ _ _ hsq')
    intro heq
    change pairValue d 2 _ _ _ = pairValue d (d - 2) _ _ _ at heq
    rw [heq, hu'] at hu
    rw [heq, hv'] at hv
    omega
  refine deletionCount_ge_of_disjoint (by decide) (fun j => a (f j).val) ?_ ?_ ?_
  · intro j i
    obtain ⟨hsq, hlt, h₁, h₂⟩ := hT (f j).val (f j).property
    fin_cases i
    · exact Finset.mem_Icc.mpr ⟨pairValue_pos hsq, h₁⟩
    · exact Finset.mem_Icc.mpr ⟨pairValue_pos (hswap _ _ _ hsq), h₂⟩
  · intro j
    refine ⟨⟨(f j).val.1 * (f j).val.2.1 * (f j).val.2.2, ?_⟩, ?_⟩
    · rw [Fin.prod_univ_two]
      exact pairValue_mul_pairValue hd
    · intro i i'
      have h := hsep (f j).property (f j).property
      fin_cases i <;> fin_cases i' <;> simp_all [Ne.symm h]
  · intro j j' hj i i' h
    obtain ⟨hsq, _, _, _⟩ := hT (f j).val (f j).property
    obtain ⟨hsq', _, _, _⟩ := hT (f j').val (f j').property
    have close (hh : (f j).val = (f j').val) := hj (f.injective (Subtype.ext hh))
    fin_cases i <;> fin_cases i'
    · obtain ⟨h₁, h₂, h₃⟩ := pairValue_eq_inj (by omega) (by omega) hsq hsq' h
      exact close (Prod.ext h₁ (Prod.ext h₂ h₃))
    · exact hsep (f j).property (f j').property h
    · exact hsep (f j').property (f j).property h.symm
    · obtain ⟨h₁, h₂, h₃⟩ := pairValue_eq_inj (by omega) (by omega)
        (hswap _ _ _ hsq) (hswap _ _ _ hsq') h
      exact close (Prod.ext h₂ (Prod.ext h₁ h₃))

end

end Problem34
