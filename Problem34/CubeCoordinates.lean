module

public import Problem34.CubeCount
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! The exponents one and two determine squarefree coordinates `u,v` of a cube-free
number. The larger kernel condition becomes `u < v`. Restoring the cube factor `t^3`
gives the bijection `(u,v,t) ↦ u*v^2*t^3`. -/

namespace Problem34

noncomputable section

/-- The two kernels swap the roles of the two prime-exponent classes. -/
private theorem cubeKernel_forms (a : ℕ) :
    let u := kernelFactor 1 (powerKernel 3 a)
    let v := kernelFactor 2 (powerKernel 3 a)
    Squarefree (u * v) ∧ powerKernel 3 a = u * v ^ 2 ∧ complementKernel 3 a = u ^ 2 * v := by
  dsimp only
  set u := kernelFactor 1 (powerKernel 3 a)
  set v := kernelFactor 2 (powerKernel 3 a)
  have hu : u ≠ 0 := kernelFactor_ne_zero _ _
  have hv : v ≠ 0 := kernelFactor_ne_zero _ _
  have hval (p : ℕ) :
      (u.factorization p = if a.factorization p % 3 = 1 then 1 else 0) ∧
      (v.factorization p = if a.factorization p % 3 = 2 then 1 else 0) := by
    simp [u, v, factorization_kernelFactor (by decide : (1 : ℕ) ≠ 0),
      factorization_kernelFactor (by decide : (2 : ℕ) ≠ 0), factorization_powerKernel]
  refine ⟨Nat.squarefree_of_factorization_le_one (mul_ne_zero hu hv) ?_, ?_, ?_⟩
  · intro p
    rw [Nat.factorization_mul hu hv, Finsupp.add_apply, (hval p).1, (hval p).2]
    split_ifs <;> omega
  · apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) (mul_ne_zero hu (pow_ne_zero _ hv))
    intro p
    rw [factorization_powerKernel, Nat.factorization_mul hu (pow_ne_zero _ hv), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hval p).1, (hval p).2]
    split_ifs <;> omega
  · apply Nat.eq_of_factorization_eq (complementKernel_ne_zero _ _)
      (mul_ne_zero (pow_ne_zero _ hu) hv)
    intro p
    rw [factorization_complementKernel, Nat.factorization_mul (pow_ne_zero _ hu) hv,
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (hval p).1, (hval p).2]
    split_ifs <;> omega

/-- Recover the two coordinates when their product is squarefree. -/
private theorem cubeCoordinates_of_squarefree {u v : ℕ} (h : Squarefree (u * v)) :
    powerKernel 3 (u * v ^ 2) = u * v ^ 2 ∧ complementKernel 3 (u * v ^ 2) = u ^ 2 * v ∧
    kernelFactor 1 (u * v ^ 2) = u ∧ kernelFactor 2 (u * v ^ 2) = v := by
  have hu : u ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have hv : v ≠ 0 := right_ne_zero_of_mul h.ne_zero
  have hsum (p : ℕ) : u.factorization p + v.factorization p ≤ 1 := by
    simpa only [Nat.factorization_mul hu hv, Finsupp.add_apply] using h.natFactorization_le_one p
  have hleft (p : ℕ) : (u * v ^ 2).factorization p = u.factorization p + 2 * v.factorization p := by
    rw [Nat.factorization_mul hu (pow_ne_zero _ hv), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
  have hright (p : ℕ) :
      (u ^ 2 * v).factorization p = 2 * u.factorization p + v.factorization p := by
    rw [Nat.factorization_mul (pow_ne_zero _ hu) hv, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) (mul_ne_zero hu (pow_ne_zero _ hv))
    intro p
    rw [factorization_powerKernel, hleft]
    have := hsum p
    omega
  · apply Nat.eq_of_factorization_eq (complementKernel_ne_zero _ _)
      (mul_ne_zero (pow_ne_zero _ hu) hv)
    intro p
    rw [factorization_complementKernel, hleft, hright]
    have := hsum p
    omega
  · apply Nat.eq_of_factorization_eq (kernelFactor_ne_zero _ _) hu
    intro p
    rw [factorization_kernelFactor (by decide : (1 : ℕ) ≠ 0), hleft]
    have := hsum p
    split_ifs <;> omega
  · apply Nat.eq_of_factorization_eq (kernelFactor_ne_zero _ _) hv
    intro p
    rw [factorization_kernelFactor (by decide : (2 : ℕ) ≠ 0), hleft]
    have := hsum p
    split_ifs <;> omega

/-- Compare the kernels after cancelling their common factor. -/
private theorem smaller_complement_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    u ^ 2 * v < u * v ^ 2 ↔ u < v := by
  rw [pow_two, pow_two, mul_right_comm u u v, ← mul_assoc]
  exact Nat.mul_lt_mul_left (Nat.mul_pos hu hv)

/-- The triples whose associated numbers comprise the larger cube-kernel classes in `[1,n]`. -/
def cubeTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  let I := Finset.Icc 1 n
  exact (I ×ˢ (I ×ˢ I)).filter fun x =>
    Squarefree (x.1 * x.2.1) ∧ x.1 < x.2.1 ∧ x.1 * x.2.1 ^ 2 * x.2.2 ^ 3 ≤ n

/-- Positivity and the product bound imply the individual upper bounds. -/
theorem mem_cubeTriples {n u v t : ℕ} :
    (u, v, t) ∈ cubeTriples n ↔
      Squarefree (u * v) ∧ u < v ∧ 0 < t ∧ u * v ^ 2 * t ^ 3 ≤ n := by
  classical
  simp only [cubeTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, h.1.2.2.1, h.2.2.2⟩, ?_⟩
  rintro ⟨h, huv, ht, hn⟩
  have hu := Nat.pos_of_ne_zero (left_ne_zero_of_mul h.ne_zero)
  have hv := Nat.pos_of_ne_zero (right_ne_zero_of_mul h.ne_zero)
  have ha : 0 < u * v ^ 2 * t ^ 3 := Nat.mul_pos (Nat.mul_pos hu (pow_pos hv _)) (pow_pos ht _)
  have hub : u ≤ n := (Nat.le_of_dvd ha (dvd_mul_of_dvd_left (dvd_mul_right u _) _)).trans hn
  have hvb : v ≤ n := (Nat.le_of_dvd ha (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _)).trans hn
  have htb : t ≤ n :=
    (Nat.le_of_dvd ha (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)).trans hn
  exact ⟨⟨⟨hu, hub⟩, ⟨hv, hvb⟩, ⟨ht, htb⟩⟩, h, huv, hn⟩

/-- The selected side has the larger kernel. -/
private theorem mem_cubeLargerSide_iff {n a : ℕ} :
    a ∈ cubeLargerSide n ↔ a ∈ Finset.Icc 1 n ∧ complementKernel 3 a < powerKernel 3 a := by
  classical
  exact Finset.mem_filter

/-- Count the larger-kernel classes by triples with `u*v` squarefree, `u < v` and `t > 0`. -/
theorem card_cubeLargerSide_eq_card_cubeTriples (n : ℕ) :
    (cubeLargerSide n).card = (cubeTriples n).card := by
  symm
  refine Finset.card_nbij' (fun x => x.1 * x.2.1 ^ 2 * x.2.2 ^ 3)
    (fun a => (kernelFactor 1 (powerKernel 3 a), kernelFactor 2 (powerKernel 3 a),
      Nat.floorRoot 3 a)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v, t⟩ hmem
    obtain ⟨hsq, huv, ht, hn⟩ := mem_cubeTriples.mp hmem
    obtain ⟨hK, hC, _, _⟩ := cubeCoordinates_of_squarefree hsq
    have hu := Nat.pos_of_ne_zero (left_ne_zero_of_mul hsq.ne_zero)
    have hv := Nat.pos_of_ne_zero (right_ne_zero_of_mul hsq.ne_zero)
    have huv₀ := mul_ne_zero hu.ne' (pow_ne_zero 2 hv.ne')
    have hpow : powerKernel 3 (u * v ^ 2 * t ^ 3) = u * v ^ 2 :=
      (powerKernel_mul_pow huv₀ ht.ne').trans hK
    have hcomp := (complementKernel_eq_of_powerKernel_eq (powerKernel_mul_pow huv₀ ht.ne')).trans hC
    refine mem_cubeLargerSide_iff.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hu (pow_pos hv _)) (pow_pos ht _), hn⟩, ?_⟩
    rw [hcomp, hpow]
    exact (smaller_complement_iff hu hv).mpr huv
  · intro a ha
    obtain ⟨hmem, hlt⟩ := mem_cubeLargerSide_iff.mp ha
    obtain ⟨ha₁, haₙ⟩ := Finset.mem_Icc.mp hmem
    have ha₀ : a ≠ 0 := by omega
    obtain ⟨hsq, hK, hC⟩ := cubeKernel_forms a
    set u := kernelFactor 1 (powerKernel 3 a)
    set v := kernelFactor 2 (powerKernel 3 a)
    have hu := Nat.pos_of_ne_zero (kernelFactor_ne_zero 1 (powerKernel 3 a))
    have hv := Nat.pos_of_ne_zero (kernelFactor_ne_zero 2 (powerKernel 3 a))
    have ht : 0 < Nat.floorRoot 3 a :=
      Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, ha₀⟩)
    have hrec := eq_powerKernel_mul_floorRoot_pow (by decide : (3 : ℕ) ≠ 0) ha₀
    rw [hK] at hrec
    rw [hK, hC] at hlt
    exact mem_cubeTriples.mpr ⟨hsq, (smaller_complement_iff hu hv).mp hlt, ht, hrec ▸ haₙ⟩
  · rintro ⟨u, v, t⟩ hm
    obtain ⟨hsq, _, ht, _⟩ := mem_cubeTriples.mp hm
    obtain ⟨hK, _, hU, hV⟩ := cubeCoordinates_of_squarefree hsq
    have h₀ : u * v ^ 2 ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hsq.ne_zero)
      (pow_ne_zero _ (right_ne_zero_of_mul hsq.ne_zero))
    have hr := floorRoot_mul_pow_of_powerKernel_eq (by decide : (3 : ℕ) ≠ 0) h₀ ht.ne' hK
    simp only [powerKernel_mul_pow h₀ ht.ne', hK, hU, hV, hr]
  · intro a ha
    have ha₀ : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (mem_cubeLargerSide_iff.mp ha).1).1
    have hrec := eq_powerKernel_mul_floorRoot_pow (by decide : (3 : ℕ) ≠ 0) ha₀
    rw [(cubeKernel_forms a).2.1] at hrec
    exact hrec.symm

end

end Problem34
