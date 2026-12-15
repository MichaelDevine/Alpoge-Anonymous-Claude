import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {R : Type} [CommRing R] {k : ℕ}

structure CoreArithmeticNs2444 (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, CoreArithmeticEchelonNs2 (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem coeff_sum_exists_lem_12 (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [coeff_sum_mem_of_nat_deg_lem_2 φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => core_arithmetic_eq_lem_11760 _ _ _

private theorem CoreArithmeticNs2444.inj_exists_lem (hb : CoreArithmeticNs2444 n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem CoreArithmeticNs2444.witt_subspace_eq_zero_lem_10 (hb : CoreArithmeticNs2444 n b) (hφ : CoreArithmeticEchelonNs2 k φ) (h : CoreArithmeticEchelonNs4 m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := coeff_sum_exists_lem_12 φ b q e
  rw [h'] at h
  exact core_arithmetic_eq_zero_of_sum_lem_4 hb.inj_exists_lem.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem CoreArithmeticNs2444.witt_subspace_lt_of_poly_coeff_lem (hb : CoreArithmeticNs2444 n b) (hφ : CoreArithmeticEchelonNs2 k φ) {a : Fin k} {e : ℕ}
    (h : CoreArithmeticEchelonNs4 (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := coeff_sum_exists_lem_12 φ b q e
  rw [h']
  exact coeff_sum_mem_lem_14 hb.inj_exists_lem.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.witt_subspace_eq_zero_lem_10 hφ h (Int.ofNat_lt.2 hp)

theorem CoreArithmeticNs2444.polynomial_rings_eq_zero_lem_8 (hb : CoreArithmeticNs2444 n b) (hφ : CoreArithmeticEchelonNs2 k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.witt_subspace_eq_zero_lem_10 (m := -1) hφ (h ▸ CoreArithmeticEchelonNs4.mvpoly_poly_eq_lem_20) (by omega)

private theorem core_arithmetic_eq_lem_11544 {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem core_arithmetic_eq_lem_19584 (hf : CoreArithmeticEchelonNs2 (k + 1) f) : CoreArithmeticNs2444 (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => core_arithmetic_eq_lem_11544⟩

theorem core_arithmetic_eq_lem_21322 {l : ℕ} (hb : ∀ a : Fin k, CoreArithmeticEchelonNs2 (l + a) (b a)) : CoreArithmeticNs2444 (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def mvpolyPolyIdealDef (p : CoreArithmeticNs30 k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem inj_eq_lem_350 : Function.Injective (mvpolyPolyIdealDef : CoreArithmeticNs30 k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [mvpolyPolyIdealDef] at h
  obtain rfl : j = j' := core_arithmetic_eq_lem_11544 (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem polynomial_rings_prop_lem_1846 (hφ : CoreArithmeticEchelonNs2 k φ) (hf : CoreArithmeticEchelonNs2 (k + 1) f) (p : CoreArithmeticNs30 k) :
    CoreArithmeticEchelonNs2 (mvpolyPolyIdealDef p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
