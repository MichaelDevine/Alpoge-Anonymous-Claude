module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def mvpolyLocalizationDef_8 : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field mvpolyLocalizationDef_8 :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero mvpolyLocalizationDef_8 :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ mvpolyLocalizationDef_8), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem kaehler_mvpoly_ne_zero_lem :
    KaehlerDifferential.D ℚ mvpolyLocalizationDef_8
      (algebraMap (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := mvpolyLocalizationDef_8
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

private theorem mvpoly_ring_hom_exists_lem_3 :
    ∃ ψ : HomogeneousLocalization.Away aux_sym_8591 (X 0) →+* mvpolyLocalizationDef_8,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk aux_sym_8591 (aux_sym_3373 0) 1 (X 1)
          (by simpa using aux_sym_3373 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := mvpolyLocalizationDef_8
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
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away aux_sym_8591 (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem mvpoly_ring_hom_exists_lem [IsIntegral aux_sym_3157]
    [Nonempty (auxDef_10157 0)] :
    ∃ ι : aux_sym_3157.functionField →+* mvpolyLocalizationDef_8,
      ι auxDef_1694 =
        algebraMap (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) mvpolyLocalizationDef_8 (X 0) := by
  obtain ⟨ψ, hψ, h_step_1804⟩ := mvpoly_ring_hom_exists_lem_3
  have hU : IsAffineOpen (auxDef_10157 0) :=
    Proj.isAffineOpen_basicOpen aux_sym_8591 (X 0) (aux_sym_3373 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen aux_sym_3157 (auxDef_10157 0) hU
  let e := (Proj.basicOpenIsoAway aux_sym_8591 (X 0) (aux_sym_3373 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(aux_sym_3157, auxDef_10157 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← h_step_1804]
  change IsFractionRing.lift _ (algebraMap Γ(aux_sym_3157, auxDef_10157 0)
    aux_sym_3157.functionField (e (HomogeneousLocalization.Away.mk aux_sym_8591
      (aux_sym_3373 0) 1 (X 1) (by simpa using aux_sym_3373 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem aux_lem_25625 : kaehlerDef_2 := by
  intro _ _
  let := schemeRingHomDef_11
  obtain ⟨ι, hι⟩ := mvpoly_ring_hom_exists_lem
  let : Algebra aux_sym_3157.functionField mvpolyLocalizationDef_8 := ι.toAlgebra
  have : IsScalarTower ℚ aux_sym_3157.functionField mvpolyLocalizationDef_8 :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap aux_sym_3157.functionField mvpolyLocalizationDef_8).comp
        (algebraMap ℚ aux_sym_3157.functionField))) q
  intro hD
  apply kaehler_mvpoly_ne_zero_lem
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ aux_sym_3157.functionField mvpolyLocalizationDef_8
    auxDef_1694
  rw [hD, map_zero] at this
  exact this.symm

end aux_sym_5167.V.aux_sym_956
