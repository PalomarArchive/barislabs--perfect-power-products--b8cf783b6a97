module

public import Problem34.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Root

@[expose] public section

/-!
# Pair products and power-free factors

Each positive number is a power-free factor times a `d`th power. Taking prime exponents
modulo `d` partitions the positive numbers into classes. The product of two numbers is
a `d`th power precisely when their classes have complementary exponents.
-/

namespace Problem34

open Finsupp

noncomputable section

/-- The factor obtained by applying a zero-preserving map to all prime exponents. -/
def exponentPart (f : ℕ → ℕ) (h : f 0 = 0) (a : ℕ) : ℕ :=
  (a.factorization.mapRange f h).prod (· ^ ·)

/-- A product of powers of primes is nonzero. -/
private theorem exponentPart_ne_zero {f : ℕ → ℕ} (h : f 0 = 0) (a : ℕ) :
    exponentPart f h a ≠ 0 := by
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)).ne_zero

/-- The resulting prime exponents are exactly the prescribed ones. -/
private theorem factorization_exponentPart {f : ℕ → ℕ} (h : f 0 = 0) (a p : ℕ) :
    (exponentPart f h a).factorization p = f (a.factorization p) := by
  unfold exponentPart
  rw [Nat.prod_pow_factorization_eq_self]
  · rfl
  · exact fun _ hp => Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)

/-- The power-free part, obtained by reducing every prime exponent modulo `d`. -/
def powerKernel (d a : ℕ) : ℕ :=
  exponentPart (· % d) (Nat.zero_mod d) a

/-- The complementary power-free part, obtained by negating prime exponents modulo `d`. -/
def complementKernel (d a : ℕ) : ℕ :=
  exponentPart (fun e => (d - e % d) % d) (by simp) a

/-- The power-free part is positive. -/
theorem powerKernel_ne_zero (d a : ℕ) : powerKernel d a ≠ 0 :=
  exponentPart_ne_zero _ _

/-- The complementary part is positive. -/
theorem complementKernel_ne_zero (d a : ℕ) : complementKernel d a ≠ 0 :=
  exponentPart_ne_zero _ _

/-- The exponent of `p` in the power-free part is its residue modulo `d`. -/
theorem factorization_powerKernel (d a p : ℕ) :
    (powerKernel d a).factorization p = a.factorization p % d :=
  factorization_exponentPart _ _ _

/-- The exponent of `p` in the complementary part is the opposite residue modulo `d`. -/
theorem factorization_complementKernel (d a p : ℕ) :
    (complementKernel d a).factorization p = (d - a.factorization p % d) % d :=
  factorization_exponentPart _ _ _

/-- `Nat.floorRoot` removes exactly the multiples of `d` from the prime exponents. -/
theorem eq_powerKernel_mul_floorRoot_pow {d a : ℕ} (hd : d ≠ 0) (ha : a ≠ 0) :
    a = powerKernel d a * Nat.floorRoot d a ^ d := by
  have hr := Nat.floorRoot_ne_zero.mpr ⟨hd, ha⟩
  apply Nat.eq_of_factorization_eq ha (mul_ne_zero (powerKernel_ne_zero _ _) (pow_ne_zero _ hr))
  intro p
  rw [Nat.factorization_mul (powerKernel_ne_zero _ _) (pow_ne_zero _ hr), Finsupp.add_apply,
    factorization_powerKernel, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_floorRoot, Finsupp.floorDiv_apply, Nat.floorDiv_eq_div]
  exact (Nat.mod_add_div _ _).symm

/-- A positive number is a `d`th power iff its power-free part is one. -/
theorem exists_pow_iff_powerKernel_eq_one {d a : ℕ} (hd : d ≠ 0) (ha : a ≠ 0) :
    (∃ t : ℕ, a = t ^ d) ↔ powerKernel d a = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) one_ne_zero
    intro p
    simp [factorization_powerKernel, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · intro h
    exact ⟨Nat.floorRoot d a, by simpa [h] using eq_powerKernel_mul_floorRoot_pow hd ha⟩

/-- The power-free part is unchanged on multiplication by a nonzero `d`th power. -/
theorem powerKernel_mul_pow {d a t : ℕ} (ha : a ≠ 0) (ht : t ≠ 0) :
    powerKernel d (a * t ^ d) = powerKernel d a := by
  apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) (powerKernel_ne_zero _ _)
  intro p
  simp [factorization_powerKernel, Nat.factorization_mul ha (pow_ne_zero _ ht),
    Nat.factorization_pow, Nat.add_mul_mod_self_left]

/-- Factoring `a * t ^ d` recovers `t` if the positive factor `a` is power-free. -/
theorem floorRoot_mul_pow_of_powerKernel_eq {d a t : ℕ}
    (hd : d ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) (h : powerKernel d a = a) :
    Nat.floorRoot d (a * t ^ d) = t := by
  have heq := eq_powerKernel_mul_floorRoot_pow hd (mul_ne_zero ha (pow_ne_zero d ht))
  rw [powerKernel_mul_pow ha ht, h] at heq
  exact (Nat.pow_left_injective hd (Nat.mul_left_cancel (Nat.pos_of_ne_zero ha) heq)).symm

/-- The power-free part of a power-free part is itself. -/
theorem powerKernel_powerKernel (d a : ℕ) : powerKernel d (powerKernel d a) = powerKernel d a := by
  apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) (powerKernel_ne_zero _ _)
  intro p
  simp [factorization_powerKernel]

/-- The complementary part is power-free. -/
theorem powerKernel_complementKernel (d a : ℕ) :
    powerKernel d (complementKernel d a) = complementKernel d a := by
  apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) (complementKernel_ne_zero _ _)
  intro p
  simp [factorization_powerKernel, factorization_complementKernel]

/-- The power-free part of one is one. -/
@[simp] theorem powerKernel_one (d : ℕ) : powerKernel d 1 = 1 := by
  apply Nat.eq_of_factorization_eq (powerKernel_ne_zero _ _) one_ne_zero
  intro p
  simp [factorization_powerKernel]

/-- The complementary part is determined by the power-free part. -/
theorem complementKernel_eq_of_powerKernel_eq {d a b : ℕ} (h : powerKernel d a = powerKernel d b) :
    complementKernel d a = complementKernel d b := by
  apply Nat.eq_of_factorization_eq (complementKernel_ne_zero _ _) (complementKernel_ne_zero _ _)
  intro p
  have hp := congrArg (fun m : ℕ => m.factorization p) h
  simp only [factorization_powerKernel] at hp
  simp [factorization_complementKernel, hp]

/-- Two nonzero naturals agree precisely when their prime exponents agree. -/
private theorem eq_iff_exponents {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b ↔ ∀ p, a.factorization p = b.factorization p :=
  ⟨by rintro rfl p; rfl, Nat.eq_of_factorization_eq ha hb⟩

/-- In the residue range, a zero sum determines the complementary residue. -/
private theorem add_mod_eq_zero_iff {d u v : ℕ} (hu : u < d) (hv : v < d) :
    (u + v) % d = 0 ↔ v = (d - u) % d := by
  by_cases hz : u = 0
  · simp [hz, Nat.mod_eq_of_lt hv]
  rw [Nat.mod_eq_of_lt (show d - u < d by omega)]
  by_cases hlt : u + v < d
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show u + v - d < d by omega)]
    omega

/-- Two positive factors give a `d`th power precisely when their kernels are complementary. -/
theorem exists_mul_eq_pow_iff_kernel {d a b : ℕ} (hd : 0 < d) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ t : ℕ, a * b = t ^ d) ↔ powerKernel d b = complementKernel d a := by
  rw [exists_pow_iff_powerKernel_eq_one hd.ne' (mul_ne_zero ha hb),
    eq_iff_exponents (powerKernel_ne_zero _ _) one_ne_zero,
    eq_iff_exponents (powerKernel_ne_zero _ _) (complementKernel_ne_zero _ _)]
  refine forall_congr' fun p => ?_
  rw [factorization_powerKernel, Nat.factorization_mul ha hb, Finsupp.add_apply,
    Nat.factorization_one, Finsupp.zero_apply, Nat.add_mod,
    factorization_powerKernel, factorization_complementKernel]
  exact add_mod_eq_zero_iff (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)

/-- Taking the complementary kernel twice recovers the power-free part. -/
theorem complementKernel_complementKernel {d a : ℕ} (hd : 0 < d) (ha : a ≠ 0) :
    complementKernel d (complementKernel d a) = powerKernel d a := by
  obtain ⟨t, ht⟩ := (exists_mul_eq_pow_iff_kernel hd ha (complementKernel_ne_zero _ _)).mpr
    (powerKernel_complementKernel d a)
  exact ((exists_mul_eq_pow_iff_kernel hd (complementKernel_ne_zero _ _) ha).mp
    ⟨t, by simpa only [mul_comm] using ht⟩).symm

/-- The self-complementary kernel for cubes is one. -/
theorem cubeKernel_eq_complement_iff (a : ℕ) :
    powerKernel 3 a = complementKernel 3 a ↔ powerKernel 3 a = 1 := by
  rw [eq_iff_exponents (powerKernel_ne_zero _ _) (complementKernel_ne_zero _ _),
    eq_iff_exponents (powerKernel_ne_zero _ _) one_ne_zero]
  refine forall_congr' fun p => ?_
  rw [factorization_powerKernel, factorization_complementKernel, Nat.factorization_one,
    Finsupp.zero_apply]
  omega

/-- The squarefree product of primes whose exponent in `a` is exactly the positive `e`. -/
def kernelFactor (e a : ℕ) : ℕ :=
  exponentPart (fun x => if x = e ∧ e ≠ 0 then 1 else 0) (by simp [eq_comm]) a

/-- A product of distinct primes with specified exponent is positive. -/
theorem kernelFactor_ne_zero (e a : ℕ) : kernelFactor e a ≠ 0 :=
  exponentPart_ne_zero _ _

/-- The selected primes occur to exponent one in the corresponding squarefree factor. -/
theorem factorization_kernelFactor {e : ℕ} (he : e ≠ 0) (a p : ℕ) :
    (kernelFactor e a).factorization p = if a.factorization p = e then 1 else 0 := by
  simp [kernelFactor, factorization_exponentPart, he]

end

end Problem34
