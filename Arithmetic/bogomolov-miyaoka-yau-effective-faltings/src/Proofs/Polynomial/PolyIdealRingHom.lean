import Proofs.IntermediateField.IntermediateFieldKaehlerPoly3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1309

open Polynomial
open AuxNs112.AuxNs2977 (AuxNs800 alg_hom_lem_199 aux_lem_31775)

local notation "𝐗" => Polynomial.X

theorem aux_lem_20164 : IsUnit (244109376 : AuxNs800) := by
  simpa using alg_hom_lem_199 244109376 (by norm_num)

def A : AuxNs800[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : AuxNs800[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem poly_eq_lem_122 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem poly_eq_lem_70 (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem aux_eq_lem_12835 : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := poly_eq_lem_122 _

theorem aux_eq_lem_12953 : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := poly_eq_lem_70 _

theorem poly_eq_lem_157 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem poly_lem_81 : A.Monic := by
  simp only [A]
  monicity!

theorem aux_eq_lem_12191 : A.reverse = B := by
  rw [Polynomial.reverse, poly_eq_lem_157, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem aux_eq_lem_10053 : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [aux_eq_lem_12835, A]
  ring

theorem aux_eq_lem_16415 : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [aux_eq_lem_12953, B]
  ring

theorem poly_lem_78 : IsUnit (244109376 : AuxNs800[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr aux_lem_20164

theorem aux_lem_27784 : IsCoprime B (derivative B) := aux_lem_31775 poly_lem_78 aux_eq_lem_16415

theorem aux_eq_lem_7535 : A.map AuxNs800.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem aux_lem_18865 : (A.map AuxNs800.subtype).Separable := by
  rw [Polynomial.Separable, aux_eq_lem_7535]
  refine aux_lem_31775 (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [poly_eq_lem_122]
  ring

theorem coeff_eq_lem_173 : A.coeff 8 = 1 := by
  have := poly_lem_81
  rw [Monic, leadingCoeff, poly_eq_lem_157] at this
  exact this

theorem coeff_eq_lem_196 : B.coeff 0 = 1 := by
  rw [← aux_eq_lem_12191, coeff_zero_reverse]
  exact poly_lem_81

theorem coeff_eq_lem_81 : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem coeff_eq_zero_lem_51 : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem aux_mem_lem_1690 : (𝐗 : AuxNs800[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := poly_lem_78.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, aux_eq_lem_10053, ← mul_assoc, hw, one_mul]

theorem aux_sym_6812 : Algebra.FormallyUnramified AuxNs800 (AuxNs800[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId AuxNs800 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ aux_mem_lem_1690

theorem aux_decl_388 (k : Type) [Field k] [Algebra AuxNs800 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) aux_eq_lem_10053
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : AuxNs800[X])) := poly_lem_78.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end aux_sym_5167.AuxNs6225.AuxNs1309
