import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves560
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart59
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936ListsIdealEq482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart14
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs76

private theorem schemes_curves_eq_lem_758 {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem schemes_curves_prop_of_ideal_scheme_lem_82 {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : SchemesCurvesNs932.SchemesCurvesNs256 L₁ L₂') :
    SchemesCurvesNs932.SchemesCurvesNs256 L₁ L₂ := by
  subst h
  exact hbe

private theorem schemes_curves_prop_of_ideal_scheme_lem_384 {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : SchemesCurvesNs932.SchemesCurvesNs256 L₁' L₂') :
    SchemesCurvesNs932.SchemesCurvesNs256 L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem schemes_curves_prop_of_scheme_lem_548 {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (h_step_hyp_6734 : SchemesCurvesNs174 X₀)
    {t₁ t₂ : SchemesCurvesNs174 Y₀} (h : t₁ = t₂) (hp : SchemesCurvesNs566 φ t₁ h_step_hyp_6734) :
    SchemesCurvesNs566 φ t₂ h_step_hyp_6734 := by
  subst h
  exact hp

private theorem schemes_curves_prop_lem_810 (F : SchemesCurvesNs54.{u}) {X₀ : Scheme.{u}}
    (h_step_hyp_6734 : SchemesCurvesNs174 X₀) {T₁ T₂ : SchemesCurvesNs932.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : SchemesCurvesNs566 φ₁ (F T₁).toSchemesCurvesNs174 h_step_hyp_6734) :
    SchemesCurvesNs566 φ₂ (F T₂).toSchemesCurvesNs174 h_step_hyp_6734 := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem schemes_curves_prop_lem_470 {T₁ T₂ : SchemesCurvesNs932.{u}} (h : T₁ = T₂) (core_arithmetic_eq_lem_15176 : T₂.CoreArithmeticModelNs) :
    T₁.CoreArithmeticModelNs := by
  subst h
  exact core_arithmetic_eq_lem_15176

private theorem schemes_curves_prop_lem_1576 {T₁ T₂ : SchemesCurvesNs932.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem schemes_curves_prop_lem_606 {T₁ T₂ : SchemesCurvesNs932.{u}} (h : T₁ = T₂)
    (ho : T₂.IsSchemesCurvesIffPred20) : T₁.IsSchemesCurvesIffPred20 := by
  subst h
  exact ho

private theorem schemes_curves_finite_lem_54 {T₁ T₂ : SchemesCurvesNs932.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.schemesCurvesDef_52) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.schemesCurvesDef_52 := by
  subst h
  exact h₂

private theorem schemes_curves_prop_lem_610 {T₁ T₂ : SchemesCurvesNs932.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.schemesCurvesDef_52)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.schemesCurvesDef_52)
    (hd : T₂.IsSchemesCurvesPropPred64 h₂) : T₁.IsSchemesCurvesPropPred64 h₁ := by
  subst h
  exact hd

private theorem schemes_curves_prop_of_ideal_lem_182
    (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) (j c : ℕ)
    (hshift : SchemesCurvesNs544 P A)
    (W : SchemesCurvesNs932.{u}) (h_step_hyp_20602 : P W.dim) (h_det_mem_hyp_6 : W.IsSchemesCurvesIffPred20)
    (h_finite_hyp_154 : AlgebraicGeometry.LocallyOfFiniteType W.schemesCurvesDef_52) (h_le_hyp_4372 : W.IsSchemesCurvesPropPred64 h_finite_hyp_154)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (CoreArithmeticNs1746 : W.scheme.IdealSheafData)
    (h_step_hyp_49734 : SchemesCurvesNs932.SchemesCurvesNs256 E₁ E₁')
    (h_step_hyp_47272 : SchemesCurvesNs932.SchemesCurvesNs256 E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.idealDef_138 (E₁ ++ CoreArithmeticNs1746 :: E₂)).CoreArithmeticModelNs)
    (hV2 : (W.idealDef_138 (E₁' ++ CoreArithmeticNs1746 :: E₂')).CoreArithmeticModelNs)
    {X₀ : Scheme.{u}} (φ : (W.idealDef_138 (E₁ ++ CoreArithmeticNs1746 :: E₂)).scheme ⟶ X₀)
    (h_step_hyp_6734 : SchemesCurvesNs174 X₀)
    (analyticMatrixDef : SchemesCurvesNs566 φ (A j (W.idealDef_138 (E₁ ++ CoreArithmeticNs1746 :: E₂))).toSchemesCurvesNs174 h_step_hyp_6734) :
    SchemesCurvesNs566 φ (A c (W.idealDef_138 (E₁' ++ CoreArithmeticNs1746 :: E₂'))).toSchemesCurvesNs174 h_step_hyp_6734 := by
  have h_zmod_eq_hyp_14 := hshift.shift W h_step_hyp_20602 h_det_mem_hyp_6 h_finite_hyp_154 h_le_hyp_4372 E₁ E₂ E₁' E₂' CoreArithmeticNs1746 h_step_hyp_49734 h_step_hyp_47272 hV1 hV2
  rw [hlen, hlen'] at h_zmod_eq_hyp_14
  exact SchemesCurvesNs566.core_arithmetic_prop_lem_14 analyticMatrixDef h_zmod_eq_hyp_14

private theorem schemes_curves_prop_of_scheme_lem_342
    (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u}) (j c : ℕ)
    (hspec : SchemesCurvesNs880 P j (A j) IsCoreArithmeticEqPred2670) (hshift : SchemesCurvesNs544 P A)
    (V : SchemesCurvesNs932.{u}) (h_step_hyp_2370 : V.CoreArithmeticModelNs) (hP : P V.dim) (hO : V.IsSchemesCurvesIffPred20)
    (h_finite_hyp_168 : AlgebraicGeometry.LocallyOfFiniteType V.schemesCurvesDef_52) (h_step_hyp_52604 : V.IsSchemesCurvesPropPred64 h_finite_hyp_168)
    (Y : Scheme.{u}) (h_step_hyp_7324 : Y ⟶ Spec (CommRingCat.of V.base)) (mvpoly_poly_coeff_eq_lem_106 : Y ⟶ V.scheme)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth mvpoly_poly_coeff_eq_lem_106) (h_step_hyp_36240 : mvpoly_poly_coeff_eq_lem_106 ≫ V.schemesCurvesDef_52 = h_step_hyp_7324)
    (LT : List Y.IdealSheafData)
    (h_eq_hyp_4786 : ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT).CoreArithmeticModelNs)
    (hP' : P ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT).dim)
    (h_eq_hyp_4800 : ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT).IsSchemesCurvesIffPred20)
    (h_finite_hyp_122 : AlgebraicGeometry.LocallyOfFiniteType
      ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT).schemesCurvesDef_52)
    (h_step_hyp_34684 : ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT).IsSchemesCurvesPropPred64 h_finite_hyp_122)
    (CanonicalHeights : List V.scheme.IdealSheafData) (h_step_hyp_53104 : V.boundary = CanonicalHeights)
    (h_lt_hyp_1038 : j < CanonicalHeights.length) (h_lt_hyp_1864 : c < LT.length)
    (h_eq_hyp_5016 : (CanonicalHeights[j]'h_lt_hyp_1038).comap mvpoly_poly_coeff_eq_lem_106 = LT[c]'h_lt_hyp_1864)
    (h_step_hyp_31388 : SchemesCurvesNs932.SchemesCurvesNs256 (CanonicalHeights.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)) LT)
    (hpre : SchemesCurvesNs932.SchemesCurvesNs256 ((CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)) (LT.take c))
    (h_ne_zero_hyp_970 : SchemesCurvesNs932.SchemesCurvesNs256 ((CanonicalHeights.drop (j + 1)).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106))
      (LT.drop (c + 1))) :
    SchemesCurvesNs566 mvpoly_poly_coeff_eq_lem_106 (A c ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT)).toSchemesCurvesNs174
      (A j V).toSchemesCurvesNs174 := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_eq_hyp_386 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).boundary = CanonicalHeights.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) :=
    (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 V Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).trans
      (congrArg (List.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)) h_step_hyp_53104)
  have h_lt_hyp_1796 : j < V.boundary.length := by
    rw [h_step_hyp_53104]
    exact h_lt_hyp_1038
  have h_eq_hyp_5990 : (CanonicalHeights.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)).length = CanonicalHeights.length := by simp
  have h_eq_hyp_7874 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).boundary.length = CanonicalHeights.length := by
    rw [h_eq_hyp_386]
    exact h_eq_hyp_5990
  have h_lt_hyp_1480 : j < (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).boundary.length := by
    rw [h_eq_hyp_7874]
    exact h_lt_hyp_1038
  have h_step_hyp_48220 : P (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).dim := hP'
  have h_step_hyp_18454 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).IsSchemesCurvesIffPred20 := h_eq_hyp_4800
  have h_finite_hyp_154 : AlgebraicGeometry.LocallyOfFiniteType (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).schemesCurvesDef_52 := h_finite_hyp_122
  have h_step_hyp_6494 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).IsSchemesCurvesPropPred64 h_finite_hyp_154 := h_step_hyp_34684
  have h_step_hyp_2232 : SchemesCurvesNs932.SchemesCurvesNs256 LT (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).boundary :=
    schemes_curves_prop_of_ideal_scheme_lem_82 LT (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).boundary
      (CanonicalHeights.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)) h_eq_hyp_386 h_step_hyp_31388.symm
  have h_eq_hyp_7914 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).CoreArithmeticModelNs :=
    SchemesCurvesNs932.schemes_curves_eq_lem_3484 ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT)
      (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).boundary h_eq_hyp_4786 h_step_hyp_2232
  have h_eq_hyp_3506 : (CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) ++ (LT[c]'h_lt_hyp_1864)
        :: (CanonicalHeights.drop (j + 1)).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) = CanonicalHeights.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) := by
    rw [← h_eq_hyp_5016]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106))
      (schemes_curves_eq_lem_758 CanonicalHeights j h_lt_hyp_1038)
    simpa only [List.map_append, List.map_cons] using h
  have h_step_hyp_51674 : LT.take c ++ (LT[c]'h_lt_hyp_1864) :: LT.drop (c + 1) = LT :=
    schemes_curves_eq_lem_758 LT c h_lt_hyp_1864
  have h_step_hyp_44536 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138
        ((CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) ++ (LT[c]'h_lt_hyp_1864)
          :: (CanonicalHeights.drop (j + 1)).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)) = V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106 :=
    (congrArg (SchemesCurvesNs932.idealDef_138 (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106))
      (h_eq_hyp_3506.trans h_eq_hyp_386.symm)).trans (SchemesCurvesNs932.schemes_curves_eq_lem_3952 _)
  have h_step_hyp_58792 : (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138
        (LT.take c ++ (LT[c]'h_lt_hyp_1864) :: LT.drop (c + 1))
      = (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138 LT :=
    congrArg (SchemesCurvesNs932.idealDef_138 (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106)) h_step_hyp_51674
  have h_eq_hyp_3512 := hspec.schemes_curves_prop_of_scheme_lem_346 V h_step_hyp_2370 hP hO h_step_hyp_52604 h_lt_hyp_1796 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106 h_step_hyp_36240 h_eq_hyp_7914 h_step_hyp_48220 h_step_hyp_18454 h_step_hyp_6494 h_lt_hyp_1480
  have h_step_hyp_40426 : SchemesCurvesNs566 mvpoly_poly_coeff_eq_lem_106
      (A j ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138
        ((CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) ++ (LT[c]'h_lt_hyp_1864)
          :: (CanonicalHeights.drop (j + 1)).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)))).toSchemesCurvesNs174
      (A j V).toSchemesCurvesNs174 :=
    schemes_curves_prop_of_scheme_lem_548 mvpoly_poly_coeff_eq_lem_106 (A j V).toSchemesCurvesNs174
      (eq_of_heq ((A j).schemes_curves_prop_lem_1044 h_step_hyp_44536.symm)) h_eq_hyp_3512
  have hV1 : ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138
      ((CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106) ++ (LT[c]'h_lt_hyp_1864)
        :: (CanonicalHeights.drop (j + 1)).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106))).CoreArithmeticModelNs := by
    rw [h_step_hyp_44536]
    exact h_eq_hyp_7914
  have hV2 : ((V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106).idealDef_138
      (LT.take c ++ (LT[c]'h_lt_hyp_1864) :: LT.drop (c + 1))).CoreArithmeticModelNs := by
    rw [h_step_hyp_58792]
    exact h_eq_hyp_4786
  have h_eq_hyp_7486 : ((CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have h_eq_hyp_7866 : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := schemes_curves_prop_of_ideal_lem_182 P A j c hshift (V.schemeDef_36 Y h_step_hyp_7324 mvpoly_poly_coeff_eq_lem_106) h_step_hyp_48220 h_step_hyp_18454 h_finite_hyp_154 h_step_hyp_6494
    ((CanonicalHeights.take j).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106)) ((CanonicalHeights.drop (j + 1)).map (fun D => D.comap mvpoly_poly_coeff_eq_lem_106))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'h_lt_hyp_1864) hpre h_ne_zero_hyp_970 h_eq_hyp_7486 h_eq_hyp_7866 hV1 hV2 mvpoly_poly_coeff_eq_lem_106
    (A j V).toSchemesCurvesNs174 h_step_hyp_40426
  exact schemes_curves_prop_of_scheme_lem_548 mvpoly_poly_coeff_eq_lem_106 (A j V).toSchemesCurvesNs174
    (eq_of_heq ((A c).schemes_curves_prop_lem_1044 h_step_hyp_58792)) hres

variable (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u}) (j : ℕ)
  (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
  (s' : SchemesCurvesDataNs (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal
      (SchemesCurvesListsNs2.schemeDef_16 S q).mult (SchemesCurvesListsNs2.schemeDef_16 S q).boundary)
  (PolynomialRingsNs280 : SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
  (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
  (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52))

theorem schemes_curves_prop_lem_1652
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hspec : SchemesCurvesNs880 P j (A j) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (hV : S.CoreArithmeticModelNs) (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
      idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_step_hyp_23722 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_eq_hyp_6392 : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).dim)
    (hVU : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).CoreArithmeticModelNs)
    (h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).dim)
    (hVU' : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).CoreArithmeticModelNs) :
    SchemesCurvesNs566 PolynomialRingsNs280.schemesCurvesDef_12
      (A (SchemesCurvesListsNs2.schemeDef_142 S q j)
        (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0)).toSchemesCurvesNs174
      (A j (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0)).toSchemesCurvesNs174 := by
  classical
  have h_step_hyp_49100 : AlgebraicGeometry.Flat q := inferInstance
  have h_step_hyp_37116 : AlgebraicGeometry.Smooth PolynomialRingsNs280.schemesCurvesDef_12 := PolynomialRingsNs280.schemes_curves_prop_lem_36
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) := by
    have h_eq_hyp_1152 := hVU.smooth
    rwa [SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_18] at h_eq_hyp_1152
  have h_ne_zero_hyp_2064 := SchemesCurvesListsNs2.schemes_curves_prop_of_ideal_lem_334 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' h_finite_hyp_148 h_finite_hyp_58 polynomial_rings_eq_of_mvpoly_poly_lem_560 [] 0 0
  have h_eq_hyp_5208 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 [] 0 hVU
  have h_step_hyp_40914 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 [] 0 hVU
  have h_eq_hyp_9612 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV' hm h_eq_hyp_4800 s'
    h_finite_hyp_58 [] 0 hVU'
  have h_eq_hyp_9654 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV' hm h_eq_hyp_4800 s'
    h_finite_hyp_58 [] 0 hVU'
  have h_step_hyp_39754 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).boundary = s.boundary s.length := by
    simp
  have h_lt_hyp_4 : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (SchemesCurvesListsNs2.schemes_curves_le_lem_82 S s)
  have h_lt_hyp_1864 : SchemesCurvesListsNs2.schemeDef_142 S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (SchemesCurvesListsNs2.schemes_curves_lt_of_scheme_lem S q j hj h_step_hyp_23722)
      (SchemesCurvesListsNs2.schemes_curves_le_lem_82 (SchemesCurvesListsNs2.schemeDef_16 S q) s')
  have h_eq_hyp_5016 : ((s.boundary s.length)[j]'h_lt_hyp_4).comap PolynomialRingsNs280.schemesCurvesDef_12
      = (s'.boundary s'.length)[SchemesCurvesListsNs2.schemeDef_142 S q j]'h_lt_hyp_1864 :=
    SchemesCurvesListsNs2.schemes_curves_eq_lem_3742 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' j hj h_step_hyp_23722
  have h_step_hyp_31388 : SchemesCurvesNs932.SchemesCurvesNs256
      ((s.boundary s.length).map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12)) (s'.boundary s'.length) :=
    ((SchemesCurvesListsNs2.schemes_curves_eq_lem_354 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV').2).symm
  have hpre : SchemesCurvesNs932.SchemesCurvesNs256
      (((s.boundary s.length).take j).map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12))
      ((s'.boundary s'.length).take (SchemesCurvesListsNs2.schemeDef_142 S q j)) :=
    SchemesCurvesListsNs2.schemes_curves_le_lem_412 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' j (le_of_lt hj)
  have h_eq_hyp_2452 : SchemesCurvesNs932.SchemesCurvesNs256
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12))
      ((s'.boundary s'.length).take (SchemesCurvesListsNs2.schemeDef_142 S q j + 1)) := by
    have hh := SchemesCurvesListsNs2.schemes_curves_le_lem_412 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' (j + 1) hj
    rwa [SchemesCurvesListsNs2.schemes_curves_eq_of_scheme_lem_282 S q j hj h_step_hyp_23722] at hh
  have h_eq_hyp_2812 : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12)
      = (s.boundary s.length).map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12) := by
    rw [← List.map_append, List.take_append_drop]
  have h_step_hyp_43446 : (s'.boundary s'.length).take (SchemesCurvesListsNs2.schemeDef_142 S q j + 1)
        ++ (s'.boundary s'.length).drop (SchemesCurvesListsNs2.schemeDef_142 S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := schemes_curves_prop_of_ideal_scheme_lem_384 _ _ _ _ h_eq_hyp_2812 h_step_hyp_43446 h_step_hyp_31388
  have h_ne_zero_hyp_970 := SchemesCurvesListsNs2.schemes_curves_prop_of_ideal_lem_90 happ h_eq_hyp_2452
  have h_eq_hyp_5916 := schemes_curves_prop_lem_470 h_ne_zero_hyp_2064 hVU'
  have h_eq_hyp_8268 := schemes_curves_prop_lem_1576 h_ne_zero_hyp_2064 P h_step_hyp_38140
  have h_eq_hyp_254 := schemes_curves_prop_lem_606 h_ne_zero_hyp_2064 h_eq_hyp_9612
  have h_eq_hyp_632 := schemes_curves_finite_lem_54 h_ne_zero_hyp_2064 hVU'.val_fld_6262
  have h_eq_hyp_7630 := schemes_curves_prop_lem_610 h_ne_zero_hyp_2064 h_eq_hyp_632 hVU'.val_fld_6262 h_eq_hyp_9654
  have hinner := schemes_curves_prop_of_scheme_lem_342 P A IsCoreArithmeticEqPred2670 j (SchemesCurvesListsNs2.schemeDef_142 S q j) hspec hshift
    (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0) hVU h_eq_hyp_6392 h_eq_hyp_5208 hVU.val_fld_6262 h_step_hyp_40914
    (s'.obj s'.length) (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).schemesCurvesDef_52)
    PolynomialRingsNs280.schemesCurvesDef_12 h_step_hyp_37116 rfl (s'.boundary s'.length)
    h_eq_hyp_5916 h_eq_hyp_8268 h_eq_hyp_254 h_eq_hyp_632 h_eq_hyp_7630
    (s.boundary s.length) h_step_hyp_39754 h_lt_hyp_4 h_lt_hyp_1864 h_eq_hyp_5016 h_step_hyp_31388 hpre h_ne_zero_hyp_970
  exact schemes_curves_prop_lem_810 (A (SchemesCurvesListsNs2.schemeDef_142 S q j))
    (A j (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0)).toSchemesCurvesNs174 h_ne_zero_hyp_2064 PolynomialRingsNs280.schemesCurvesDef_12 PolynomialRingsNs280.schemesCurvesDef_12
    HEq.rfl hinner

include PolynomialRingsNs280 in
theorem schemes_curves_prop_lem_604
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hspec : SchemesCurvesNs880 P j (A j) IsCoreArithmeticEqPred2670)
    (h_step_hyp_30448 : SchemesCurvesNs880 P (SchemesCurvesListsNs2.schemeDef_142 S q j)
      (A (SchemesCurvesListsNs2.schemeDef_142 S q j)) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (hV : S.CoreArithmeticModelNs) (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
      idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_step_hyp_23722 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_eq_hyp_6392 : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).dim)
    (hVU : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).CoreArithmeticModelNs)
    (h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).dim)
    (hVU' : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).CoreArithmeticModelNs)
    (h_step_hyp_48006 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).dim ≤ T.dim)
    (h_step_hyp_31118 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).dim ≤ T.dim) :
    SchemesCurvesNs566 q
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) (SchemesCurvesListsNs2.schemeDef_16 S q) s'
        [] 0 (SchemesCurvesListsNs2.schemeDef_142 S q j)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  classical
  have h_step_hyp_15650 : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (SchemesCurvesListsNs2.schemes_curves_le_lem_82 S s)
  have h_lt_hyp_426 : SchemesCurvesListsNs2.schemeDef_142 S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (SchemesCurvesListsNs2.schemes_curves_lt_of_scheme_lem S q j hj h_step_hyp_23722)
      (SchemesCurvesListsNs2.schemes_curves_le_lem_82 (SchemesCurvesListsNs2.schemeDef_16 S q) s')
  obtain ⟨artin_galois_eq_lem_782, h_zmod_eq_hyp_14, -⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A IsCoreArithmeticEqPred2670 j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 h_finite_hyp_148 h_step_hyp_48006 h_eq_hyp_6392 hVU h_step_hyp_15650 (by simp)
  obtain ⟨h_le_hyp_5362, h_step_hyp_26834, -⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A IsCoreArithmeticEqPred2670
    (SchemesCurvesListsNs2.schemeDef_142 S q j) h_step_hyp_30448 (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (SchemesCurvesListsNs2.schemeDef_16 S q) hV' hm h_eq_hyp_4800 s' [] 0 h_finite_hyp_58 h_step_hyp_31118 h_step_hyp_38140 hVU' h_lt_hyp_426 (by simp)
  rw [h_zmod_eq_hyp_14, h_step_hyp_26834]
  refine schemes_curves_prop_of_ideal_scheme_lem_552 q s _ s' _ hinv PolynomialRingsNs280 ?_
  exact SchemesCurvesNs654.toData2
    (SchemesCurvesNs566.schemes_curves_nonempty_of_scheme_lem_2
      (schemes_curves_prop_lem_1652 (P := P) (A := A) (IsCoreArithmeticEqPred2670 := IsCoreArithmeticEqPred2670) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (PolynomialRingsNs280 := PolynomialRingsNs280) (h_finite_hyp_148 := h_finite_hyp_148) (h_finite_hyp_58 := h_finite_hyp_58) (h_eq_hyp_2502 := h_eq_hyp_2502)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (h_eq_hyp_4800 := h_eq_hyp_4800) (hj := hj) (h_step_hyp_23722 := h_step_hyp_23722) (h_eq_hyp_6392 := h_eq_hyp_6392) (hVU := hVU) (h_step_hyp_38140 := h_step_hyp_38140)
        (hVU' := hVU'))).some

include PolynomialRingsNs280 in
def schemesCurvesDef_150
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hspec : SchemesCurvesNs880 P j (A j) IsCoreArithmeticEqPred2670)
    (h_step_hyp_30448 : SchemesCurvesNs880 P (SchemesCurvesListsNs2.schemeDef_142 S q j)
      (A (SchemesCurvesListsNs2.schemeDef_142 S q j)) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (hV : S.CoreArithmeticModelNs) (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
      idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_step_hyp_23722 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_eq_hyp_6392 : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).dim)
    (hVU : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).CoreArithmeticModelNs)
    (h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).dim)
    (hVU' : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).CoreArithmeticModelNs)
    (h_step_hyp_48006 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [] 0).dim ≤ T.dim)
    (h_step_hyp_31118 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 [] 0).dim ≤ T.dim) :
    SchemesCurvesNs654 q
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) (SchemesCurvesListsNs2.schemeDef_16 S q) s'
        [] 0 (SchemesCurvesListsNs2.schemeDef_142 S q j)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).schemesCurvesDef_138.toSchemesCurvesNs174 :=
  (SchemesCurvesNs566.schemes_curves_nonempty_of_scheme_lem_2
    (schemes_curves_prop_lem_604 (P := P) (A := A) (IsCoreArithmeticEqPred2670 := IsCoreArithmeticEqPred2670) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (PolynomialRingsNs280 := PolynomialRingsNs280) (h_finite_hyp_148 := h_finite_hyp_148) (h_finite_hyp_58 := h_finite_hyp_58)
      (hinv := hinv) (T := T) (h_eq_hyp_2502 := h_eq_hyp_2502) (hspec := hspec) (h_step_hyp_30448 := h_step_hyp_30448)
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_eq_hyp_4800 := h_eq_hyp_4800)
      (hj := hj) (h_step_hyp_23722 := h_step_hyp_23722) (h_eq_hyp_6392 := h_eq_hyp_6392) (hVU := hVU) (h_step_hyp_38140 := h_step_hyp_38140) (hVU' := hVU')
      (h_step_hyp_48006 := h_step_hyp_48006) (h_step_hyp_31118 := h_step_hyp_31118))).some

end SchemesCurvesNs76

end SchemesCurvesNs936

end
