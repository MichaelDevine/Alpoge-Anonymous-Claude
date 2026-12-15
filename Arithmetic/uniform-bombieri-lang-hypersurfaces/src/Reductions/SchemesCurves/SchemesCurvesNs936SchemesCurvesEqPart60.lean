import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs970

private theorem schemes_curves_eq_of_ideal_scheme_lem_482 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : SchemesCurvesNs590 p I₁ m₁ E₁)
    (s₂ : SchemesCurvesNs590 p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toSchemesCurvesNs174 = s₂.toSchemesCurvesNs174 := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem schemes_curves_eq_of_ideal_scheme_lem_90 {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have det_exists_lem_30 : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [det_exists_lem_30, ← scheme_eq_of_closed_lem_30 (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem schemes_curves_le_of_ideal_supp_lem_16 (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56)
    (i : ℕ) (hi : i < s.length) (J : (s.IsAbsEqPred4 i).IdealSheafData)
    (matrix_eq_zero_lem_168 : (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))) ⊆ ((J.support : Set ↥(s.IsAbsEqPred4 i)))) :
    J ≤ s.center i :=
  core_arithmetic_prop_lem_2620.scheme_fld_20 T.base (s.IsAbsEqPred4 i) (s.schemesCurvesDef_52 i ≫ T.schemesCurvesDef_52) (s.center i)
    (s.schemes_curves_subset_lem_8 i hi) J matrix_eq_zero_lem_168

theorem schemes_curves_prop_of_scheme_lem_458
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (P : ℕ → Prop) (h_step_hyp_34060 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs880 P 0 A B)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52, T.IsSchemesCurvesPropPred64 hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.schemesCurvesDef_52 = q)
    (hcov : IsIdealAbsIdealIffPred2 T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.schemeDef_36 V q ψ).CoreArithmeticModelNs ∧
      SchemesCurvesNs138 ψ (A (T.schemeDef_36 V q ψ)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := hV.val_fld_6262
  have : AlgebraicGeometry.QuasiCompact T.schemesCurvesDef_52 := hV.quasiCompact
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.schemes_curves_eq_lem_40
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have InfPlacePrimeCardStruct : (T.schemeDef_36 V q ψ).CoreArithmeticModelNs := core_arithmetic_prop_lem_2620.scheme_fld_14 T hV V q ψ hcomp
  have h_finite_hyp_4 : AlgebraicGeometry.LocallyOfFiniteType q := InfPlacePrimeCardStruct.val_fld_6262
  have h_prod_mem_hyp_44 : T.IsSchemesCurvesIffPred20 := (T.schemes_curves_le_lem_36).2 hO
  have hP' : P (T.schemeDef_36 V q ψ).dim := by
    refine h_step_hyp_34060 _ _ ?_ hP
    exact core_arithmetic_prop_lem_2620.schemes_curves_le_of_scheme_lem_70 V T.scheme ψ hV.schemes_curves_lt_lem_116
  have h_eq_hyp_4800 : (T.schemeDef_36 V q ψ).IsSchemesCurvesIffPred20 := by
    rw [SchemesCurvesNs932.schemes_curves_le_lem_36]
    intro x
    exact le_of_eq_of_le (schemes_curves_eq_of_ideal_scheme_lem_772 T.base T.schemesCurvesDef_52 ψ T.ideal x) (hO _)
  have h_step_hyp_40508 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult := hD hft
  have h_eq_hyp_5752 : SchemesCurvesNs350 T.base q (T.ideal.comap ψ) T.mult :=
    core_arithmetic_prop_lem_2620.scheme_eq_lem_74 T hV V q ψ hcomp h_step_hyp_40508
  have hD' : ∀ h_finite_hyp_128 : AlgebraicGeometry.LocallyOfFiniteType (T.schemeDef_36 V q ψ).schemesCurvesDef_52,
      (T.schemeDef_36 V q ψ).IsSchemesCurvesPropPred64 h_finite_hyp_128 := fun _ => h_eq_hyp_5752
  have hj' : 0 < (T.schemeDef_36 V q ψ).boundary.length := by
    simpa [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166] using hlen
  have analyticMatrixDef : SchemesCurvesNs566 ψ (A (T.schemeDef_36 V q ψ)).toSchemesCurvesNs174 (A T).toSchemesCurvesNs174 :=
    hspec.schemes_curves_prop_of_scheme_lem_346 T hV hP h_prod_mem_hyp_44 (hD _) hlen V q ψ hcomp InfPlacePrimeCardStruct hP' h_eq_hyp_4800 (hD' _) hj'
  refine ⟨InfPlacePrimeCardStruct, core_arithmetic_prop_lem_2620.schemes_curves_eq_lem_1760 V T.scheme ψ _ _ analyticMatrixDef ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP h_prod_mem_hyp_44 (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (core_arithmetic_prop_lem_2620.supp_mem_lem_56 T hV (A T) i hi x hx)

theorem schemes_curves_prop_lem_1042
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (P : ℕ → Prop) (h_step_hyp_34060 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs880 P 0 A B)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52, T.IsSchemesCurvesPropPred64 hft)
    (h_le_hyp_88 : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs822 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : T.boundary = H₁ :: N)
    (hV₂ : (T.idealDef_138 (H₂ :: N)).CoreArithmeticModelNs)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs646 T.base T.schemesCurvesDef_52 T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs646 T.base T.schemesCurvesDef_52 T.ideal T.mult H₂) :
    (A T).toSchemesCurvesNs174.SchemesCurvesNs26 (A (T.idealDef_138 (H₂ :: N))).toSchemesCurvesNs174 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := hV.val_fld_6262
  have : AlgebraicGeometry.QuasiCompact T.schemesCurvesDef_52 := hV.quasiCompact
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  have h_step_hyp_45366 : SchemesCurvesNs108 T.schemesCurvesDef_52 (H₁ :: N) := by
    rw [← supp_coeff_le_of_mvpoly_poly_lem_80]; exact hV.val_fld_1686
  have h_step_hyp_32774 : SchemesCurvesNs108 T.schemesCurvesDef_52 (H₂ :: N) := hV₂.val_fld_1686
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, h_finite_hyp_4, h_step_hyp_39220, h_step_hyp_21980, h_step_hyp_36718, hidl, h_iff_hyp_86, hNN, hmax⟩ :=
    core_arithmetic_prop_lem_2620.val_fld_1544 T.base T.scheme T.schemesCurvesDef_52 T.ideal T.mult hV.one_le_mult h_le_hyp_88 hO
      N H₁ H₂ h_step_hyp_45366 h_step_hyp_32774 hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.schemesCurvesDef_52) := hqc
  have h_step_hyp_61636 : ψ₂ ≫ (T.idealDef_138 (H₂ :: N)).schemesCurvesDef_52 = ψ₁ ≫ T.schemesCurvesDef_52 := h_step_hyp_39220.symm
  obtain ⟨h_step_hyp_6514, h_step_hyp_41424⟩ :=
    schemes_curves_prop_of_scheme_lem_458 core_arithmetic_prop_lem_2620 P h_step_hyp_34060 A B hspec T hV hP hO hD
      (by simp [supp_coeff_le_of_mvpoly_poly_lem_80]) V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁ hψ₁ hqc rfl h_step_hyp_21980
  obtain ⟨h_step_hyp_53148, h_step_hyp_27340⟩ :=
    schemes_curves_prop_of_scheme_lem_458 core_arithmetic_prop_lem_2620 P h_step_hyp_34060 A B hspec (T.idealDef_138 (H₂ :: N)) hV₂
      (by rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_62]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_486])
      V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₂ hψ₂ hqc h_step_hyp_61636 h_step_hyp_36718
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.schemesCurvesDef_52) := h_step_hyp_6514.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.schemesCurvesDef_52) := h_finite_hyp_4
  have h_step_hyp_41336 : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]
    simp only [List.map_cons]
    rw [h_iff_hyp_86, hNN]
  have h_step_hyp_26376 : T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁
      = (T.idealDef_138 (H₂ :: N)).schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₂ := by
    show SchemesCurvesNs932.mk T.base V (ψ₁ ≫ T.schemesCurvesDef_52) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = SchemesCurvesNs932.mk T.base V (ψ₁ ≫ T.schemesCurvesDef_52) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, h_step_hyp_41336]
  have h_step_hyp_25818 : (A (T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁)).toSchemesCurvesNs174
      = (A ((T.idealDef_138 (H₂ :: N)).schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₂)).toSchemesCurvesNs174 :=
    schemes_curves_eq_of_ideal_scheme_lem_482 _ _ hidl rfl h_step_hyp_41336 (congr_arg_heq A h_step_hyp_26376)
  rw [← h_step_hyp_25818] at h_step_hyp_27340
  obtain ⟨c, hc0, h_step_hyp_28884, hcle⟩ :=
    core_arithmetic_prop_lem_2620.val_fld_5690 T.base V (ψ₁ ≫ T.schemesCurvesDef_52) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁))
      (fun i hi => core_arithmetic_prop_lem_2620.schemes_curves_le_lem_408 (T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁) h_step_hyp_6514
        (A (T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁)) i hi)
      (fun i hi J matrix_eq_zero_lem_168 => schemes_curves_le_of_ideal_supp_lem_16 core_arithmetic_prop_lem_2620 (T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁)
        (A (T.schemeDef_36 V (ψ₁ ≫ T.schemesCurvesDef_52) ψ₁)) i hi J matrix_eq_zero_lem_168)
  refine SchemesCurvesNs174.schemes_curves_prop_of_ideal_supp_lem_4 (A T).toSchemesCurvesNs174
    (A (T.idealDef_138 (H₂ :: N))).toSchemesCurvesNs174 core_arithmetic_prop_lem_2620.ideal_supp_scheme_le_lem_2 h_step_hyp_41424 h_step_hyp_27340 ?_ ?_ ?_ ?_ c ?_ h_step_hyp_28884 hcle
  · intro i hi x hx
    exact h_step_hyp_21980 (core_arithmetic_prop_lem_2620.supp_mem_lem_56 T hV (A T) i hi x hx)
  · intro i hi x hx
    exact h_step_hyp_36718 (core_arithmetic_prop_lem_2620.supp_mem_lem_56 (T.idealDef_138 (H₂ :: N)) hV₂
      (A (T.idealDef_138 (H₂ :: N))) i hi x hx)
  · intro i hi J matrix_eq_zero_lem_168
    exact schemes_curves_le_of_ideal_supp_lem_16 core_arithmetic_prop_lem_2620 T (A T) i hi J (SetLike.coe_subset_coe.mpr matrix_eq_zero_lem_168)
  · intro i hi J matrix_eq_zero_lem_168
    exact schemes_curves_le_of_ideal_supp_lem_16 core_arithmetic_prop_lem_2620 (T.idealDef_138 (H₂ :: N)) (A (T.idealDef_138 (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr matrix_eq_zero_lem_168)
  · rw [hc0]
    exact schemes_curves_eq_of_ideal_scheme_lem_90 _ _ ψ₁ ψ₂ hmax

end SchemesCurvesNs970

end SchemesCurvesNs936
