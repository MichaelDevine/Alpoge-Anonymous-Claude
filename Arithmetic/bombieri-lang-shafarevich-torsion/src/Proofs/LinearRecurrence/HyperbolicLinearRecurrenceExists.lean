import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs948MvpolyPoly184
import Proofs.MatrixLinear.PolynomialRingsNs948MvpolyPolyEq

open Arithmetic2.V.SchemeSetting MvPolynomial Arithmetic2.Hyperbolic.PolynomialRingsNs948

namespace Arithmetic2.Hyperbolic

theorem linear_recurrence_exists_lem_118 : IsCoreArithmeticEqPred40 := by
  intro h_step_hyp_8570 k K _ _ _ _ n Y ξ hn hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : Algebra (MvPolynomial (Fin (m + 1)) k) K := (aeval ξ).toRingHom.toAlgebra
  have hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p := fun _ => rfl
  have hinj := mvpoly_poly_inj_prop_lem_12 hξ.1 hφ
  let : Algebra (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) k)
      (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    polynomial_rings_finite_of_mvpoly_poly_lem_2 hξ hφ Y
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have : CharZero (FractionRing (MvPolynomial (Fin (m + 1)) k)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (MvPolynomial (Fin (m + 1)) k)) K).injective).2
      inferInstance
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin (m + 1)) k)) K := inferInstance
  obtain ⟨h, infPlaceFinPlaceDiscrDef, hhx⟩ := mvpoly_poly_ne_zero_lem_318 hξ hφ Y
  refine ⟨fun E => ?_, ?_⟩
  · have matrix_eq_zero_lem_168 : ∀ b, ∃ J, PolynomialRingsNs948.CoreArithmeticNs2390 k ξ J
        (algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E * Y.x b ^ E) := fun b =>
      polynomial_rings_exists_of_mvpoly_poly_lem_74 h_step_hyp_8570 hξ.1 hφ (by rw [← mul_pow]; exact (hhx b).pow E)
    choose J matrix_eq_zero_lem_168 using matrix_eq_zero_lem_168
    exact ⟨Finset.univ.sup J, algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E,
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 infPlaceFinPlaceDiscrDef),
      fun b => (matrix_eq_zero_lem_168 b).mono (Finset.le_sup (Finset.mem_univ b))⟩
  · obtain ⟨ι, _, bv, Δ, hΔ, h_integral_eq_hyp, h_sum_hyp_218⟩ := polynomial_rings_eq_lem_2502 (A := MvPolynomial (Fin (m + 1)) k)
      (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) (K := K)
    have hC : ∀ a, ∃ J, PolynomialRingsNs948.CoreArithmeticNs2390 k ξ J (bv a) := fun a =>
      polynomial_rings_exists_of_mvpoly_poly_lem_74 h_step_hyp_8570 hξ.1 hφ (h_integral_eq_hyp a)
    choose C0 val_fld_5594 using hC
    refine ⟨Fintype.card ι * (Finset.univ.sup C0 + 1) ^ m, fun E j i r s h0 matrixLinearDef_1242 hs => ?_⟩
    have key := matrix_linear_prop_of_mvpoly_poly_lem_532 (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) h_step_hyp_8570 hξ.1 hφ
      bv Δ hΔ h_sum_hyp_218 (C0 := Finset.univ.sup C0)
      (fun a => (val_fld_5594 a).mono (Finset.le_sup (Finset.mem_univ a))) Y h infPlaceFinPlaceDiscrDef hhx s h0 matrixLinearDef_1242 hs
    refine key.trans ?_
    set S := Finset.univ.sup C0
    have h1 : j + i + S + 1 ≤ (S + 1) * (j + i + 1) := by nlinarith
    have h2 : (j + i + S + 1) ^ m ≤ (S + 1) ^ m * (j + i + 1) ^ m := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 m
    rw [Nat.add_sub_cancel]
    calc Fintype.card ι * (i * (j + i + S + 1) ^ m)
        ≤ Fintype.card ι * (i * ((S + 1) ^ m * (j + i + 1) ^ m)) := by gcongr
      _ = Fintype.card ι * (S + 1) ^ m * i * (j + i + 1) ^ m := by ring

end Arithmetic2.Hyperbolic
