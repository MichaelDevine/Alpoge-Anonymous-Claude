import Proofs.SchemesCurves.ConvexMeasureNs34IdealPrimeNe

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs512

open Polynomial
open ConvexMeasureNs34.SchemesCurvesNs424 (ConvexMeasureNs174 ideal_prime_eq_lem_46 coprime_prop_lem_40)

local notation "𝐗" => Polynomial.X

theorem linear_recurrence_eq_lem_616 : IsUnit (244109376 : ConvexMeasureNs174) := by
  simpa using ideal_prime_eq_lem_46 244109376 (by norm_num)

def A : ConvexMeasureNs174[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : ConvexMeasureNs174[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem deriv_eq_lem_540 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem deriv_eq_lem_338 (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem deriv_eq_lem_710 : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := deriv_eq_lem_540 _

theorem deriv_nat_deg_eq_lem_22 : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := deriv_eq_lem_338 _

theorem deg_nat_deg_eq_lem_20 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem linear_recurrence_eq_lem_492 : A.Monic := by
  simp only [A]
  monicity!

theorem poly_deriv_eq_lem_90 : A.reverse = B := by
  rw [Polynomial.reverse, deg_nat_deg_eq_lem_20, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem deriv_eq_lem_548 : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [deriv_eq_lem_710, A]
  ring

theorem deriv_eq_lem_864 : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [deriv_nat_deg_eq_lem_22, B]
  ring

theorem deriv_coprime_eq_lem : IsUnit (244109376 : ConvexMeasureNs174[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr linear_recurrence_eq_lem_616

theorem deriv_coprime_eq_lem_2 : IsCoprime B (derivative B) := coprime_prop_lem_40 deriv_coprime_eq_lem deriv_eq_lem_864

theorem separable_eq_lem_10 : A.map ConvexMeasureNs174.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem poly_separable_eq_lem : (A.map ConvexMeasureNs174.subtype).Separable := by
  rw [Polynomial.Separable, separable_eq_lem_10]
  refine coprime_prop_lem_40 (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [deriv_eq_lem_540]
  ring

theorem coeff_eq_lem_882 : A.coeff 8 = 1 := by
  have := linear_recurrence_eq_lem_492
  rw [Monic, leadingCoeff, deg_nat_deg_eq_lem_20] at this
  exact this

theorem coeff_eq_lem_1026 : B.coeff 0 = 1 := by
  rw [← poly_deriv_eq_lem_90, coeff_zero_reverse]
  exact linear_recurrence_eq_lem_492

theorem coeff_eq_zero_lem_140 : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem ideal_deriv_coeff_eq_zero_lem : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem mvpoly_poly_mem_lem_184 : (𝐗 : ConvexMeasureNs174[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := deriv_coprime_eq_lem.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, deriv_eq_lem_548, ← mul_assoc, hw, one_mul]

theorem discr_log_prime_le_lem : Algebra.FormallyUnramified ConvexMeasureNs174 (ConvexMeasureNs174[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId ConvexMeasureNs174 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ mvpoly_poly_mem_lem_184

theorem InjMvpolyPolyStruct (k : Type) [Field k] [Algebra ConvexMeasureNs174 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) deriv_eq_lem_548
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : ConvexMeasureNs174[X])) := deriv_coprime_eq_lem.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end Arithmetic2.Parshin.ArtinGaloisNs512
