import Proofs.MatrixLinear.LinearRecurrenceNs130SumEqSubmodule
import Proofs.CoreArithmetic.LinearRecurrenceNs130WittSubspaceEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

private def sumDef_192 {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem submodule_eq_lem_456 {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ} (h : x ≠ x') :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have det_exists_lem_30 : Subalgebra.toSubmodule (AlgHom.equalizer x x') = LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have coeff_ne_zero_of_val_lem : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e => h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [det_exists_lem_30, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective coeff_ne_zero_of_val_lem)).rank_eq]
  simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_744 (cl : LinearRecurrenceNs64) (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) {g k : ℕ} {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs)
    (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : ∀ j : Fin k, x (sumDef_192 C j) = x' (sumDef_192 C j)) :
    x = x' := by
  by_contra coeff_ne_zero_of_val_lem
  refine coeff_ne_zero_of_val_lem (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := sum_eq_of_submodule_lem_28 cl convexMeasureDef_662 hC _ (submodule_eq_lem_456 coeff_ne_zero_of_val_lem) (k := k) (by omega)
    (by omega) y
  have e' : y = y' + ∑ j, a j • sumDef_192 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, core_arithmetic_mem_lem_12, sumDef_192] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def schemes_curves_eq_lem_426 {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (sumDef_192 C k) - x' (sumDef_192 C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (sumDef_192 C j) - x' (sumDef_192 C j)) * MvPolynomial.X j

private theorem matrix_linear_prop_of_mvpoly_poly_lem_444 {g k : ℕ} {C : CoreArithmeticNs2430 ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (schemes_curves_eq_lem_426 C k x x') = x (sumDef_192 C k) - x' (sumDef_192 C k) +
      ∑ j : Fin k, (x (sumDef_192 C j) - x' (sumDef_192 C j)) * a j := by
  simp only [schemes_curves_eq_lem_426, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem matrix_linear_ne_zero_lem_536 (cl : LinearRecurrenceNs64) (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) {g k : ℕ} {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs)
    (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') : schemes_curves_eq_lem_426 C k x x' ≠ 0 := fun e =>
  h (polynomial_rings_eq_of_mvpoly_poly_lem_744 cl convexMeasureDef_662 hC hk fun j => by
    have h0 := matrix_linear_prop_of_mvpoly_poly_lem_444 x x' (0 : Fin k → ℂ)
    have h1 := matrix_linear_prop_of_mvpoly_poly_lem_444 x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem SchemesCurvesNs296 : IsArtinGaloisEqPred2004 := by
  classical
  intro cl convexMeasureDef_662 fl dl g k C B hC hB hk
  have hfin := core_arithmetic_finite_lem_10 convexMeasureDef_662 fl dl (convexMeasureDef_662.1 g C hC) hB
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, schemes_curves_eq_lem_426 C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    matrix_linear_ne_zero_lem_536 cl convexMeasureDef_662 hC hk (Finset.mem_offDiag.1 hp).2.2, fun a φ hQ hφ x hx x' hx' e => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', coeff_ne_zero_of_val_lem⟩) ?_
  have e' : φ = sumDef_192 C k + ∑ j, a j • sumDef_192 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, core_arithmetic_mem_lem_12, sumDef_192, shift] using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at e
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_444, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination e

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
