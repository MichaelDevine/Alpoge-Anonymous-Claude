module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq
public import Proofs.SchemesCurves.SchemeSettingIdealPrimeIff
public import Proofs.SchemesCurves.SchemeSettingIdealLe70
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesNe
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolyStruct422

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry SchemesCurvesNs610

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private lemma schemes_curves_eq_lem_4072 {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma schemes_curves_eq_lem_3892 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (core_arithmetic_eq_lem_1284 : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [schemes_curves_eq_lem_4072, schemes_curves_eq_lem_4072, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht core_arithmetic_eq_lem_1284)]

private lemma schemes_curves_eq_lem_1876 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (core_arithmetic_eq_lem_1284 : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [schemes_curves_eq_lem_4072, schemes_curves_eq_lem_4072, smul_smul, mul_assoc, mul_inv_cancel₀ core_arithmetic_eq_lem_1284, mul_one]

private lemma schemes_curves_eq_lem_302 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (core_arithmetic_eq_lem_1284 : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [schemes_curves_eq_lem_4072, schemes_curves_eq_lem_4072, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma schemes_curves_eq_lem_2716 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (core_arithmetic_eq_lem_1284 : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [schemes_curves_eq_lem_4072, schemes_curves_eq_lem_4072, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma schemes_curves_ne_zero_lem_58 : mvpolyPolyDef_254 - 1 ≠ 0 := by
  intro h
  have h1 : mvpolyPolyDef_254 = 1 := sub_eq_zero.mp h
  apply schemes_curves_eq_lem_3130
  change KaehlerDifferential.D ℚ schemesCurvesDef_468.K mvpolyPolyDef_254 = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma mvpoly_poly_eq_lem_1636 {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (mvpolyPolyDef_560.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [mvpolyPolyDef_560]

private lemma schemes_curves_eq_lem_638 :
    schemesCurvesDef_608 0 = mvpolyPolyDef_254 * (mvpolyPolyDef_254 - 1) := by
  refine (mvpoly_poly_eq_lem_1636 (A := schemesCurvesDef_468.K)
    (fun i => schemesCurvesDef_714 i / schemesCurvesDef_714 0)).trans ?_
  change (1 : schemesCurvesDef_468.K) / 1 * (mvpolyPolyDef_254 / 1) * (mvpolyPolyDef_254 / 1 - 1 / 1) = _
  ring

private lemma schemes_curves_prop_lem_406 :
    schemesCurvesDef_608 1 = mvpolyPolyDef_254⁻¹ * (1 - mvpolyPolyDef_254⁻¹) := by
  have ht : mvpolyPolyDef_254 ≠ 0 := schemes_curves_eq_lem_1572
  refine (mvpoly_poly_eq_lem_1636 (A := schemesCurvesDef_468.K)
    (fun i => schemesCurvesDef_714 i / schemesCurvesDef_714 1)).trans ?_
  change (1 : schemesCurvesDef_468.K) / mvpolyPolyDef_254 * (mvpolyPolyDef_254 / mvpolyPolyDef_254) *
    (mvpolyPolyDef_254 / mvpolyPolyDef_254 - 1 / mvpolyPolyDef_254) = _
  rw [div_self ht, one_div, mul_one]

theorem schemes_curves_ne_zero_lem_172 : IsArtinGaloisEqPred1056 := by
  intro heq i x
  have ht : mvpolyPolyDef_254 ≠ 0 := schemes_curves_eq_lem_1572
  have core_arithmetic_eq_lem_1284 : mvpolyPolyDef_254 - 1 ≠ 0 := schemes_curves_ne_zero_lem_58
  rcases ideal_le_lem_70 x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : PolynomialRingsNs314 (X := mvpolyPolySchemeDef_2) x schemesCurvesDef_108 :=
      (schemes_curves_mem_lem_234 x).1.1 hx
    have hs' : algebraMap (schemesCurvesDef_468.X.presheaf.stalk x) schemesCurvesDef_468.K s =
        mvpolyPolyDef_254 := hs
    refine ⟨0, hx, schemesCurvesDef_322 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (schemesCurvesDef_468.X.presheaf.stalk x) schemesCurvesDef_468.K
        (schemesCurvesDef_468.X.presheaf.germ (schemesCurvesDef_322 0).1 x hx h) =
        mvpolyPolyDef_254 * (mvpolyPolyDef_254 - 1) := (hg x hx).trans schemes_curves_eq_lem_638
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact schemes_curves_eq_lem_3892 (k := ℚ) mvpolyPolyDef_254 ht core_arithmetic_eq_lem_1284
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact schemes_curves_eq_lem_1876 (k := ℚ) mvpolyPolyDef_254 core_arithmetic_eq_lem_1284
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : PolynomialRingsNs314 (X := mvpolyPolySchemeDef_2) x schemesCurvesDef_108⁻¹ :=
      (schemes_curves_mem_lem_234 x).2.1 hx
    have hs' : algebraMap (schemesCurvesDef_468.X.presheaf.stalk x) schemesCurvesDef_468.K s =
        mvpolyPolyDef_254⁻¹ := hs
    refine ⟨1, hx, schemesCurvesDef_322 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (schemesCurvesDef_468.X.presheaf.stalk x) schemesCurvesDef_468.K
        (schemesCurvesDef_468.X.presheaf.germ (schemesCurvesDef_322 1).1 x hx h) =
        mvpolyPolyDef_254⁻¹ * (1 - mvpolyPolyDef_254⁻¹) := (hg x hx).trans schemes_curves_prop_lem_406
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (schemesCurvesDef_468.X.presheaf.stalk x) schemesCurvesDef_468.K (-s) =
        -mvpolyPolyDef_254⁻¹ :=
      ((algebraMap (schemesCurvesDef_468.X.presheaf.stalk x) schemesCurvesDef_468.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact schemes_curves_eq_lem_302 (k := ℚ) mvpolyPolyDef_254 ht core_arithmetic_eq_lem_1284
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact schemes_curves_eq_lem_2716 (k := ℚ) mvpolyPolyDef_254 ht core_arithmetic_eq_lem_1284

end Arithmetic2.V.SchemeSetting
