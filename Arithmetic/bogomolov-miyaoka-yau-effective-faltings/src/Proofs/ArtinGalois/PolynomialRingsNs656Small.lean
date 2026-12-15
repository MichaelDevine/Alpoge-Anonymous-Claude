import Proofs.PolynomialRings.PolynomialRingsNs656PolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs656
open MvPolynomial IntermediateField

theorem small {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hu : Transcendental ℂ u)
    [FiniteDimensional ℂ⟮u⟯ K] : ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧
      Q.degreeOf 1 ≤ Module.finrank ℂ⟮u⟯ K := by
  let F := ℂ⟮u⟯
  let w : F := ⟨u, mem_adjoin_simple_self ℂ u⟩
  let φ : Polynomial ℂ →+* F := (Polynomial.aeval w).toRingHom
  letI : Algebra (Polynomial ℂ) F := φ.toAlgebra
  have hcomp : (algebraMap F K).comp (algebraMap (Polynomial ℂ) F) = (Polynomial.aeval u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [RingHom.algebraMap_toAlgebra, φ]
    · simp [RingHom.algebraMap_toAlgebra, φ, w]
  have h_inj_hyp_216 : Function.Injective ((algebraMap F K).comp (algebraMap (Polynomial ℂ) F)) := by
    rw [hcomp]; exact (transcendental_iff_injective.1 hu)
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) F) := fun a b h =>
    h_inj_hyp_216 (by simp only [RingHom.comp_apply, h])
  haveI : FaithfulSMul (Polynomial ℂ) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have surj : ∀ z : F, ∃ x y, z = algebraMap (Polynomial ℂ) F x / algebraMap (Polynomial ℂ) F y := by
    intro z
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := u) z.1).1 z.2
    refine ⟨r, s, (algebraMap F K).injective ?_⟩
    rw [map_div₀]
    have h1 := RingHom.congr_fun hcomp r
    have h2 := RingHom.congr_fun hcomp s
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
    exact hrs
  haveI : IsFractionRing (Polynomial ℂ) F := IsFractionRing.of_field (R := Polynomial ℂ) (K := F) surj
  have h_eq_hyp_7176 : IsIntegral F v := IsIntegral.of_finite F v
  let m := minpoly F v
  have hm0 : m ≠ 0 := minpoly.ne_zero h_eq_hyp_7176
  obtain ⟨b, hb, hQp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) m
  set MatrixLinearNs1438 := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) m
  have polynomial_rings_eq_lem_496 : algebraMap (Polynomial ℂ) F b ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hb)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : b • m = Polynomial.C (algebraMap (Polynomial ℂ) F b) * m := by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have IsPolyCoeffNatDegLePred6 : MatrixLinearNs1438.natDegree = m.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hQp, polynomial_rings_eq_of_mvpoly_poly_lem_560, Polynomial.natDegree_C_mul polynomial_rings_eq_lem_496]
  have h_ne_zero_hyp_240 : MatrixLinearNs1438 ≠ 0 := by
    intro h
    have : b • m = 0 := by rw [← hQp, h, Polynomial.map_zero]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at this
    exact hm0 ((mul_eq_zero.1 this).resolve_left (Polynomial.C_ne_zero.2 polynomial_rings_eq_lem_496))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : MatrixLinearNs1438.eval₂ (Polynomial.aeval u).toRingHom v = 0 := by
    rw [← hcomp, ← Polynomial.eval₂_map, hQp, polynomial_rings_eq_of_mvpoly_poly_lem_560]
    rw [← Polynomial.aeval_def, map_mul, minpoly.aeval, mul_zero]
  let ι : Polynomial ℂ →+* MvPolynomial (Fin 1) ℂ := (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℂ)).toRingHom
  have hι : (aeval fun _ : Fin 1 => u).toRingHom.comp ι = (Polynomial.aeval u).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [ι]
    · simp [ι]
  have h_inj_hyp_198 : Function.Injective ι := fun a b h => by
    have := congrArg (aeval fun _ : Fin 1 => u) h
    have h1 := RingHom.congr_fun hι a
    have h2 := RingHom.congr_fun hι b
    simp only [RingHom.comp_apply] at h1 h2
    exact (transcendental_iff_injective.1 hu) (h1.symm.trans (Eq.trans this h2))
  let CoreArithmeticNs3418 := (finSuccEquiv ℂ 1).symm (MatrixLinearNs1438.map ι)
  refine ⟨rename matrix_linear_eq_lem_2540 CoreArithmeticNs3418, ?_, ?_, ?_⟩
  · intro h
    have h1 : CoreArithmeticNs3418 = 0 := rename_injective _ (Equiv.injective matrix_linear_eq_lem_2540) (by rw [h, map_zero])
    have h2 : MatrixLinearNs1438.map ι = 0 := by
      rw [← (finSuccEquiv ℂ 1).apply_symm_apply (MatrixLinearNs1438.map ι)]
      show (finSuccEquiv ℂ 1) CoreArithmeticNs3418 = 0
      rw [h1, map_zero]
    exact h_ne_zero_hyp_240 (Polynomial.map_injective ι h_inj_hyp_198 (by rw [h2, Polynomial.map_zero]))
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_502, polynomial_rings_eq_of_mvpoly_poly_lem_968, AlgEquiv.apply_symm_apply, Polynomial.eval₂_map, hι]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12
  · have h1 := degreeOf_rename_of_injective (Equiv.injective matrix_linear_eq_lem_2540) (p := CoreArithmeticNs3418) 0
    rw [show matrix_linear_eq_lem_2540 0 = 1 from rfl] at h1
    rw [h1, ← natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply,
      Polynomial.natDegree_map_eq_of_injective h_inj_hyp_198, IsPolyCoeffNatDegLePred6]
    exact minpoly.natDegree_le v

end Arithmetic2.EffectiveForm.PolynomialRingsNs656
