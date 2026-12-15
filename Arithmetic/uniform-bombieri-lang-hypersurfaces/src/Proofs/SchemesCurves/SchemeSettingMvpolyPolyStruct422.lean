module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def MvpolyPolyStruct422 : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field MvpolyPolyStruct422 :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero MvpolyPolyStruct422 :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ MvpolyPolyStruct422), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem mvpoly_poly_ne_zero_lem_58 :
    KaehlerDifferential.D ℚ MvpolyPolyStruct422
      (algebraMap (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := MvpolyPolyStruct422
  let b := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ S L).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ L (algebraMap S L (X i)) := fun i => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact X_ne_zero 0
  intro hD
  have h1 : algebraMap S L (X 1) =
      (algebraMap S L (X 1) / algebraMap S L (X 0)) * algebraMap S L (X 0) :=
    (div_mul_cancel₀ _ h0).symm
  have key : b 1 = (algebraMap S L (X 1) / algebraMap S L (X 0)) • b 0 := by
    rw [hb 1, hb 0, h1, Derivation.leibniz, ← h1, hD, smul_zero, add_zero]
  have := congr_arg (fun v => b.repr v 1) key
  simp at this

private theorem mvpoly_poly_inj_eq_lem_34 :
    ∃ ψ : HomogeneousLocalization.Away mvpolyPolySubmoduleDef_20 (X 0) →+* MvpolyPolyStruct422,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 0) 1 (X 1)
          (by simpa using mvpoly_poly_mem_lem_104 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := MvpolyPolyStruct422
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact X_ne_zero 0
  have hunit : ∀ s : Submonoid.powers (X 0 : S), IsUnit (algebraMap S L s) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ h0
  let φ : Localization.Away (X 0 : S) →+* L :=
    IsLocalization.lift (S := Localization.Away (X 0 : S)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (X 0 : S))
      (S := Localization.Away (X 0 : S)) (hg := hunit)).mpr fun x y => ?_
    constructor
    · intro h
      rw [← IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit x, h,
        IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit y]
    · intro h
      rw [hinj h]
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away mvpolyPolySubmoduleDef_20 (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem mvpoly_poly_eq_lem_406 [IsIntegral mvpolyPolySchemeDef_2]
    [Nonempty (coreArithmeticDef_2152 0)] :
    ∃ ι : mvpolyPolySchemeDef_2.functionField →+* MvpolyPolyStruct422,
      ι schemesCurvesDef_108 =
        algebraMap (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) MvpolyPolyStruct422 (X 0) := by
  obtain ⟨ψ, hψ, h_step_hyp_2088⟩ := mvpoly_poly_inj_eq_lem_34
  have hU : IsAffineOpen (coreArithmeticDef_2152 0) :=
    Proj.isAffineOpen_basicOpen mvpolyPolySubmoduleDef_20 (X 0) (mvpoly_poly_mem_lem_104 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen mvpolyPolySchemeDef_2 (coreArithmeticDef_2152 0) hU
  let e := (Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 (X 0) (mvpoly_poly_mem_lem_104 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← h_step_hyp_2088]
  change IsFractionRing.lift _ (algebraMap Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 0)
    mvpolyPolySchemeDef_2.functionField (e (HomogeneousLocalization.Away.mk mvpolyPolySubmoduleDef_20
      (mvpoly_poly_mem_lem_104 0) 1 (X 1) (by simpa using mvpoly_poly_mem_lem_104 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem schemes_curves_eq_lem_3130 : IsSchemesCurvesNeZeroPred4 := by
  intro _ _
  let := schemesCurvesDef_262
  obtain ⟨ι, hι⟩ := mvpoly_poly_eq_lem_406
  let : Algebra mvpolyPolySchemeDef_2.functionField MvpolyPolyStruct422 := ι.toAlgebra
  have : IsScalarTower ℚ mvpolyPolySchemeDef_2.functionField MvpolyPolyStruct422 :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap mvpolyPolySchemeDef_2.functionField MvpolyPolyStruct422).comp
        (algebraMap ℚ mvpolyPolySchemeDef_2.functionField))) q
  intro hD
  apply mvpoly_poly_ne_zero_lem_58
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ mvpolyPolySchemeDef_2.functionField MvpolyPolyStruct422
    schemesCurvesDef_108
  rw [hD, map_zero] at this
  exact this.symm

end Arithmetic2.V.SchemeSetting
