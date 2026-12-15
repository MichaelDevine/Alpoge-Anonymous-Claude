module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart19

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 Arithmetic2.AbelianHeights TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def mvpolyPolyDef_1076 (y : ι → K) (m : ℕ) : MvPolynomial ι B →ₗ[B] abs_exists_lem_108 B y m :=
  LinearMap.codRestrict _ ((aeval y).toLinearMap ∘ₗ homogeneousComponent m) fun G =>
    coeff_deg_iff_of_mvpoly_poly_lem.2 ⟨_, homogeneousComponent_isHomogeneous m G, rfl⟩

variable (B) (T : Type) [CommRing T] [Algebra B T]

private def mvpolyPolyDef_66 (y : ι → K) (m : ℕ) : MvPolynomial ι T →ₗ[T] T ⊗[B] abs_exists_lem_108 B y m :=
  (mvpolyPolyDef_1076 y m).baseChange T ∘ₗ (algebraTensorAlgEquiv B T).symm.toLinearMap

variable {B T}

private theorem matrix_linear_eq_of_mvpoly_poly_lem_510 (y : ι → K) (m : ℕ) (H : MvPolynomial ι B) :
    mvpolyPolyDef_66 B T y m (map (algebraMap B T) H) = 1 ⊗ₜ mvpolyPolyDef_1076 y m H := by
  simp [mvpolyPolyDef_66, algebraTensorAlgEquiv_symm_map]

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_130 {y : ι → K} (hg : IsMvpolyPolyIdealEqZeroPred10 B y) (m : ℕ)
    {G : MvPolynomial ι T} (hG : G ∈ mvpolyPolyIdealDef_150 B T y) : mvpolyPolyDef_66 B T y m G = 0 := by
  suffices ∀ P, mvpolyPolyDef_66 B T y m (P * G) = 0 by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d t =>
      have h0 : mvpolyPolyDef_1076 y m (monomial d 1 * H) = 0 :=
        Subtype.ext (hg _ (by rw [map_mul, RingHom.mem_ker.1 hH, mul_zero]) m)
      rw [show monomial d t * map (algebraMap B T) H =
          t • map (algebraMap B T) (monomial d 1 * H) by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one],
        map_smul, matrix_linear_eq_of_mvpoly_poly_lem_510, h0, tmul_zero, smul_zero]
    | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]
  | zero => simp
  | add x z _ _ hx hz => exact fun P => by rw [mul_add, map_add, hx, hz, add_zero]
  | smul a x _ hx => exact fun P => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem mvpoly_poly_eq_lem_982 (y : ι → K) (m : ℕ) (z : T ⊗[B] abs_exists_lem_108 B y m) :
    ∃ G : MvPolynomial ι T, G.IsHomogeneous m ∧ mvpolyPolyDef_66 B T y m G = z := by
  induction z using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨H, hH, hs⟩ := coeff_deg_iff_of_mvpoly_poly_lem.1 s.2
    refine ⟨t • map (algebraMap B T) H, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      exact (hH.map _).C_mul t
    · rw [map_smul, matrix_linear_eq_of_mvpoly_poly_lem_510, smul_tmul', smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by simp [mvpolyPolyDef_1076, homogeneousComponent_eq_self hH, hs])
  | add z w hz hw =>
    obtain ⟨G, hG, rfl⟩ := hz
    obtain ⟨H, hH, rfl⟩ := hw
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩

private theorem matrix_linear_eq_of_mvpoly_poly_lem_402 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ)
    (G : MvPolynomial ι T) : (polynomialRingsDef_474 B y o m).baseChange T (mvpolyPolyDef_66 B T y m G) =
      aeval (fun a => (polynomialRingsDef_374 B T hy o a : T ⊗[B] convexMeasureDef_208 B y))
        (homogeneousComponent m G) := by
  obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv (σ := ι) B T).surjective G
  induction x using TensorProduct.inductionOn with
  | tmul t H =>
    have hc : homogeneousComponent m (map (algebraMap B T) H) =
        map (algebraMap B T) (homogeneousComponent m H) := by
      ext d
      simp only [coeff_homogeneousComponent, coeff_map]
      split_ifs <;> simp
    have core_arithmetic_eq_lem_15176 : aeval (R := B) (fun a => (polynomialRingsDef_612 B hy o a : convexMeasureDef_208 B y))
        (homogeneousComponent m H) = polynomialRingsDef_474 B y o m (mvpolyPolyDef_1076 y m H) := by
      refine Subtype.ext ?_
      have h := comp_aeval_apply (R := B) (f := fun a => (polynomialRingsDef_612 B hy o a : convexMeasureDef_208 B y))
        (convexMeasureDef_208 B y).val (homogeneousComponent m H)
      simp only [Subalgebra.coe_val] at h
      rw [h]
      simp only [polynomialRingsDef_474, mvpolyPolyDef_1076, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, polynomialRingsDef_612, div_eq_inv_mul (y _)]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_186 (homogeneousComponent_isHomogeneous m H), inv_pow,
        inv_mul_eq_div]
    rw [algebraTensorAlgEquiv_tmul]
    simp only [map_smul]
    rw [hc, matrix_linear_eq_of_mvpoly_poly_lem_510, aeval_map_algebraMap, LinearMap.baseChange_tmul, ← core_arithmetic_eq_lem_15176,
      ← Algebra.TensorProduct.includeRight_apply, comp_aeval_apply]
    rfl
  | add x w hx hw => simp only [map_add, hx, hw]

theorem matrix_linear_eq_lem_9526 : IsMvpolyPolyInjNeZeroPred2 := by
  intro B K ι T _ _ _ _ _ y hy o m hg hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨G, h_measurable_hyp_90, rfl⟩ := mvpoly_poly_eq_lem_982 y m z
  refine matrix_linear_eq_zero_of_mvpoly_poly_lem_130 hg m (hG G h_measurable_hyp_90 ?_)
  rwa [matrix_linear_eq_of_mvpoly_poly_lem_402 hy, homogeneousComponent_eq_self h_measurable_hyp_90] at hz

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
