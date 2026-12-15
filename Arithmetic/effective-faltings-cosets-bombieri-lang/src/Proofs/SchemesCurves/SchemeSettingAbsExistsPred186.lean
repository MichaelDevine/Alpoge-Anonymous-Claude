module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev IsAbsExistsPred186 (i : Fin 2) : Type :=
  Away mvpolyPolySubmoduleDef_20 (X i : MvPolynomial (Fin 2) ℚ)

private abbrev MvpolyPolyStruct396 (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev schemesCurvesDef_230 (i : Fin 2) : ℚ →+* IsAbsExistsPred186 i :=
  (algebraMap (mvpolyPolySubmoduleDef_20 0) (IsAbsExistsPred186 i)).comp (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0))

private noncomputable def mvpolyPolyDef_1100 (i j : Fin 2) : IsAbsExistsPred186 i :=
  Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) 1 (X j) (by simpa using mvpoly_poly_mem_lem_104 j)

private noncomputable def mvpolyPolyCoeffDef_46 (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* IsAbsExistsPred186 i :=
  eval₂Hom (schemesCurvesDef_230 i) fun _ ↦ mvpolyPolyDef_1100 i j

private noncomputable def mvpolyPolyDef_1050 (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def mvpolyPolyDef_1344 (i : Fin 2) :
    MvpolyPolyStruct396 i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := mvpolyPolyDef_1050 i) (by simp [mvpolyPolyDef_1050])

private lemma schemes_curves_eq_of_mvpoly_poly_lem_72 (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    mvpolyPolyDef_1344 i (algebraMap _ (MvpolyPolyStruct396 i) a) = mvpolyPolyDef_1050 i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma mvpoly_poly_eq_lem_124 (i : Fin 2) (c : ℚ) :
    (schemesCurvesDef_230 i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (MvpolyPolyStruct396 i) (C c) := by
  rfl

private lemma mvpoly_poly_eq_lem_1860 (i j : Fin 2) :
    (mvpolyPolyDef_1100 i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (MvpolyPolyStruct396 i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (MvpolyPolyStruct396 i) (X j) := by
  rw [mvpolyPolyDef_1100, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (MvpolyPolyStruct396 i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma witt_subspace_mem_of_mvpoly_poly_lem_138 {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma schemes_curves_eq_lem_2196 {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma schemes_curves_eq_lem_4106 {i j : Fin 2} (hij : j ≠ i) :
    ((mvpolyPolyDef_1344 i).comp (algebraMap (IsAbsExistsPred186 i) (MvpolyPolyStruct396 i))).comp (mvpolyPolyCoeffDef_46 i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((mvpolyPolyDef_1344 i).comp (algebraMap _ _)).comp (mvpolyPolyCoeffDef_46 i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(mvpolyPolyDef_1344 i $(mvpoly_poly_eq_lem_1860 i j))
    rw [map_mul, schemes_curves_eq_of_mvpoly_poly_lem_72, schemes_curves_eq_of_mvpoly_poly_lem_72] at h
    simpa [mvpolyPolyCoeffDef_46, mvpolyPolyDef_1050, hij] using h

private lemma surj_prop_lem_44 {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (mvpolyPolyCoeffDef_46 i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (MvpolyPolyStruct396 i) (X i ^ n)) :=
    IsLocalization.map_units (MvpolyPolyStruct396 i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have artin_galois_eq_lem_782 : (Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (MvpolyPolyStruct396 i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [artin_galois_eq_lem_782, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have IsPolyCoeffNatDegLePred6 : m i + m j = n := by
    refine schemes_curves_eq_lem_2196 hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [witt_subspace_mem_of_mvpoly_poly_lem_138 hij, ← IsPolyCoeffNatDegLePred6, pow_add]
  simp only [map_mul, map_pow, mvpolyPolyCoeffDef_46, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, mvpoly_poly_eq_lem_124]
  rw [← mvpoly_poly_eq_lem_1860 i j]
  ring

private lemma schemes_curves_prop_lem_1126 (i : Fin 2) :
    (schemesCurvesDef_230 i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (schemesCurvesDef_230 i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (mvpolyPolyCoeffDef_46 i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (schemes_curves_eq_lem_4106 hij) a
    have hb := RingHom.congr_fun (schemes_curves_eq_lem_4106 hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] IsAbsExistsPred186 i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (mvpolyPolyCoeffDef_46 i i.rev)
      ⟨hinj, surj_prop_lem_44 hij⟩) fun c ↦ by
        change mvpolyPolyCoeffDef_46 i i.rev (C c) = schemesCurvesDef_230 i c
        rw [mvpolyPolyCoeffDef_46, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma coeff_eq_zero_lem_240 : ⨆ i, coreArithmeticDef_2152 i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff mvpolyPolySubmoduleDef_20 x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem schemes_curves_eq_lem_3842 : IsSchemesCurvesEqPred148 := by
  unfold IsSchemesCurvesEqPred148 schemesCurvesDef_668
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    coeff_eq_zero_lem_240]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec mvpolyPolySubmoduleDef_20 (X i) (mvpoly_poly_mem_lem_104 i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (schemes_curves_prop_lem_1126 i)

end Arithmetic2.V.SchemeSetting
