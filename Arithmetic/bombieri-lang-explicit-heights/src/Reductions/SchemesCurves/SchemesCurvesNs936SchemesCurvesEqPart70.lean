import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordScheme198
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CompareSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936IdealMem152
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart16

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_884 {A B C : Scheme.{u}} (ι : A ⟶ B) (F G : B ⟶ C)
    (I J : C.IdealSheafData) (h : (I.comap F).comap ι = (J.comap G).comap ι) :
    I.comap (ι ≫ F) = J.comap (ι ≫ G) := by
  have hF : I.comap (ι ≫ F) = (I.comap F).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  have hG : J.comap (ι ≫ G) = (J.comap G).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hF, hG]
  exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_1050 {Y Z : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.Opens) (g : Z ⟶ U.toScheme) : J.comap (g ≫ U.ι) = (idealSchemeIdealDef_4 J U).comap g := by
  show J.comap (g ≫ U.ι) = (J.comap U.ι).comap g
  simp [Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_eq_of_ideal_scheme_lem_568 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    ∃ θ : (I.comap f).subscheme ⟶ I.subscheme,
      θ ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  have h2 : Scheme.Hom.ker I.subschemeι ≤
      Scheme.Hom.ker ((I.comap f).subschemeι ≫ f) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap I f
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι _ h2,
    AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι _ h2⟩

private theorem schemes_curves_subset_of_scheme_lem_18 {T W Z S : Scheme.{u}} (h_tendsto_hyp_154 : T ⟶ W) (h_step_hyp_39454 : W ⟶ Z)
    (θ : T ⟶ S) (σ : S ⟶ Z) (hθ : θ ≫ σ = h_tendsto_hyp_154 ≫ h_step_hyp_39454) (h_step_hyp_54378 : Z.Opens)
    (hsub : Set.range ⇑h_step_hyp_39454.base ⊆ (h_step_hyp_54378 : Set ↥Z)) :
    Set.range ⇑θ.base ⊆ Set.range ⇑((σ ⁻¹ᵁ h_step_hyp_54378).ι).base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  show σ.base (θ.base y) ∈ h_step_hyp_54378
  have hb : (θ ≫ σ).base y = (h_tendsto_hyp_154 ≫ h_step_hyp_39454).base y := by rw [hθ]
  have hb2 : σ.base (θ.base y) = h_step_hyp_39454.base (h_tendsto_hyp_154.base y) := hb
  rw [hb2]
  exact hsub ⟨h_tendsto_hyp_154.base y, rfl⟩

private theorem schemes_curves_eq_of_scheme_lem_572 {T W Z S S' Q : Scheme.{u}}
    (h_tendsto_hyp_154 : T ⟶ W) (h_step_hyp_39454 : W ⟶ Z) (σ : S ⟶ Z) (j : S' ⟶ S) (θ : T ⟶ S) (δ : T ⟶ S')
    (F G : Z ⟶ Q) (hθ : θ ≫ σ = h_tendsto_hyp_154 ≫ h_step_hyp_39454) (hδ : δ ≫ j = θ)
    (heq : j ≫ σ ≫ F = j ≫ σ ≫ G) :
    h_tendsto_hyp_154 ≫ h_step_hyp_39454 ≫ F = h_tendsto_hyp_154 ≫ h_step_hyp_39454 ≫ G := by
  have h1 : h_tendsto_hyp_154 ≫ h_step_hyp_39454 ≫ F = δ ≫ j ≫ σ ≫ F := by
    rw [← Category.assoc h_tendsto_hyp_154 h_step_hyp_39454 F, ← hθ, ← hδ]
    simp only [Category.assoc]
  have h2 : h_tendsto_hyp_154 ≫ h_step_hyp_39454 ≫ G = δ ≫ j ≫ σ ≫ G := by
    rw [← Category.assoc h_tendsto_hyp_154 h_step_hyp_39454 G, ← hθ, ← hδ]
    simp only [Category.assoc]
  rw [h1, h2, heq]

theorem schemes_curves_nonempty_of_ideal_scheme_lem_2 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : SchemesCurvesNs822 k p A μ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_step_hyp_45366 : SchemesCurvesNs108 p (H₁ :: N)) (h_step_hyp_32774 : SchemesCurvesNs108 p (H₂ :: N))
    (hadm₁ : SchemesCurvesNs646 k p A μ H₁)
    (hadm₂ : SchemesCurvesNs646 k p A μ H₂)
    (pt : P) (matrix_linear_exists_lem_288 : pt ∈ IsIdealAbsIdealIffPred2 A μ) :
    Nonempty (IdealSchemeStruct k p A μ N H₁ H₂ pt) := by
  obtain ⟨V, h_step_hyp_28078, h_mem_hyp_3818, n, c₁, c₂, γ, j₀, hH₁, hH₂, h_step_hyp_9532, h_step_hyp_51312, h_le_hyp_5870, h_le_hyp_12088, matrix_linear_eq_lem_10524, h_eq_hyp_6946,
      _, h_ne_zero_hyp_468⟩ :=
    schemes_curves_exists_of_ideal_lem_12 A hμ N H₁ H₂ h_step_hyp_45366 h_step_hyp_32774 hadm₁ hadm₂ pt matrix_linear_exists_lem_288
  have h_finite_hyp_110 : LocallyOfFiniteType (schemesCurvesDef_350 c₁ c₂ ≫ p) := inferInstance
  have h_step_hyp_14970 : IsLocallyNoetherian (schemeDef_146 c₁ c₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (f := schemesCurvesDef_350 c₁ c₂ ≫ p)
  have h_step_hyp_9014 : IsLocallyNoetherian
      ((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).subscheme := by
    have : LocallyOfFiniteType
        (((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫
          (schemesCurvesDef_350 c₁ c₂ ≫ p)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (f := ((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫
        (schemesCurvesDef_350 c₁ c₂ ≫ p))
  obtain ⟨h_step_hyp_48690, h_step_hyp_54378, h_step_hyp_44842, h_step_hyp_11550, _, h_step_hyp_6474, h_step_hyp_20424, h_step_hyp_27892⟩ :=
    schemes_curves_prop_of_ideal_scheme_lem_42 k p A hμ hinv h_step_hyp_28078 c₁ c₂ j₀
      (fun i hi => (matrix_linear_eq_lem_10524 i hi).symm) pt h_mem_hyp_3818
      ((schemes_curves_iff_of_ideal_lem_32 k p A μ h_step_hyp_28078 c₁ j₀).mp h_step_hyp_9532)
      ((schemes_curves_iff_of_ideal_lem_32 k p A μ h_step_hyp_28078 c₂ j₀).mp h_step_hyp_51312)
      h_le_hyp_5870 h_le_hyp_12088 (supp_mem_of_ideal_lem_2 k p A hμ matrix_linear_exists_lem_288)
  obtain ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554⟩ : ∃ IsArtinGaloisEqPred1428 : (schemeDef_146 c₁ c₂).affineOpens,
      schemesCurvesDef_252 c₁ c₂ pt h_mem_hyp_3818 h_step_hyp_48690 ∈ IsArtinGaloisEqPred1428.1 := by
    have hx : schemesCurvesDef_252 c₁ c₂ pt h_mem_hyp_3818 h_step_hyp_48690 ∈
        (⨆ U : (schemeDef_146 c₁ c₂).affineOpens, (U : (schemeDef_146 c₁ c₂).Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top (schemeDef_146 c₁ c₂)]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U, hU⟩
  obtain ⟨g, h_step_hyp_3412, h_step_hyp_53672⟩ :=
    IsArtinGaloisEqPred1428.2.exists_basicOpen_le (⟨schemesCurvesDef_252 c₁ c₂ pt h_mem_hyp_3818 h_step_hyp_48690, h_step_hyp_44842⟩ : h_step_hyp_54378) h_le_hyp_6554
  have h_step_hyp_41334 : IsAffineOpen ((schemeDef_146 c₁ c₂).basicOpen g) :=
    ((schemeDef_146 c₁ c₂).affineBasicOpen g).2
  have h_step_hyp_60030 : AlgebraicGeometry.Etale
      (((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂) := inferInstance
  have h_step_hyp_54398 : AlgebraicGeometry.Etale
      (((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_190 c₁ c₂) := inferInstance
  have h_step_hyp_47168 : AlgebraicGeometry.Smooth
      (((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂) := inferInstance
  have h_finite_hyp_204 : LocallyOfFiniteType
      ((((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂) ≫ p) := inferInstance
  have e1 : H₁.comap (schemesCurvesDef_350 c₁ c₂)
      = (c₁.mvpolyPolyIdealDef_54 {j₀}).comap (Limits.pullback.fst c₁.map c₂.map) :=
    (schemes_curves_eq_of_ideal_scheme_lem_1050 H₁ V (Limits.pullback.fst c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.fst c₁.map c₂.map)) hH₁)
  have e2 : H₂.comap (schemesCurvesDef_190 c₁ c₂)
      = (c₂.mvpolyPolyIdealDef_54 {j₀}).comap (Limits.pullback.snd c₁.map c₂.map) :=
    (schemes_curves_eq_of_ideal_scheme_lem_1050 H₂ V (Limits.pullback.snd c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.snd c₁.map c₂.map)) hH₂)
  have matrix_linear_eq_lem_9940 : H₁.comap (schemesCurvesDef_350 c₁ c₂) = H₂.comap (schemesCurvesDef_190 c₁ c₂) :=
    e1.trans (h_step_hyp_20424.trans e2.symm)
  refine ⟨{ W := ((schemeDef_146 c₁ c₂).basicOpen g).toScheme
          , f₁ := ((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂
          , f₂ := ((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_190 c₁ c₂
          , w := ⟨schemesCurvesDef_252 c₁ c₂ pt h_mem_hyp_3818 h_step_hyp_48690, h_step_hyp_53672⟩
          , prop_fld_2292 := h_step_hyp_41334
          , val_fld_3976 := h_step_hyp_60030
          , val_fld_2322 := h_step_hyp_54398
          , val_fld_5250 := h_finite_hyp_204
          , val_fld_5990 := ?_
          , val_fld_5488 := ?_
          , val_fld_4638 := ?_
          , val_fld_5718 := ?_
          , prop_fld_2076 := ?_
          , comp_p := ?_
          , val_fld_6732 := ?_ }⟩
  · exact schemes_curves_eq_lem_1240 c₁ c₂ pt h_mem_hyp_3818 h_step_hyp_48690
  · exact schemes_curves_eq_lem_4038 c₁ c₂ pt h_mem_hyp_3818 h_step_hyp_48690
  · refine schemes_curves_eq_of_ideal_scheme_lem_884 ((schemeDef_146 c₁ c₂).basicOpen g).ι (schemesCurvesDef_350 c₁ c₂)
      (schemesCurvesDef_190 c₁ c₂) A A ?_
    exact schemes_curves_eq_of_ideal_scheme_lem_554 _ _ ((schemeDef_146 c₁ c₂).basicOpen g)
      (fun y hy => h_step_hyp_11550 y (h_step_hyp_3412 hy))
  · refine schemes_curves_eq_of_ideal_scheme_lem_884 ((schemeDef_146 c₁ c₂).basicOpen g).ι (schemesCurvesDef_350 c₁ c₂)
      (schemesCurvesDef_190 c₁ c₂) H₁ H₂ ?_
    exact congrArg (fun J : (schemeDef_146 c₁ c₂).IdealSheafData =>
      J.comap ((schemeDef_146 c₁ c₂).basicOpen g).ι) matrix_linear_eq_lem_9940
  · intro J matrix_eq_zero_lem_168
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp matrix_eq_zero_lem_168
    have key : (N[i]'hi).comap (schemesCurvesDef_350 c₁ c₂) = (N[i]'hi).comap (schemesCurvesDef_190 c₁ c₂) := by
      obtain ⟨hnone, hsome⟩ := h_eq_hyp_6946 i hi
      have h_step_hyp_2356 : (N[i]'hi).comap (schemesCurvesDef_350 c₁ c₂)
          = (idealSchemeIdealDef_4 (N[i]'hi) V).comap (Limits.pullback.fst c₁.map c₂.map) :=
        schemes_curves_eq_of_ideal_scheme_lem_1050 _ V _
      have h_step_hyp_6696 : (N[i]'hi).comap (schemesCurvesDef_190 c₁ c₂)
          = (idealSchemeIdealDef_4 (N[i]'hi) V).comap (Limits.pullback.snd c₁.map c₂.map) :=
        schemes_curves_eq_of_ideal_scheme_lem_1050 _ V _
      rw [h_step_hyp_2356, h_step_hyp_6696]
      cases hγ : γ i with
      | none =>
        rw [hnone hγ, Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
      | some combinatoricsGraphDef_306 =>
        have h_step_hyp_38906 : combinatoricsGraphDef_306 ≠ j₀ := by
          intro h
          exact h_ne_zero_hyp_468 i (by rw [hγ, h])
        have h_eq_hyp_8134 : j₀ ∉ ({combinatoricsGraphDef_306} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact fun h => h_step_hyp_38906 h.symm
        rw [hsome combinatoricsGraphDef_306 hγ, schemes_curves_eq_lem_2858 c₁ c₂ {combinatoricsGraphDef_306}, h_step_hyp_27892 {combinatoricsGraphDef_306} h_eq_hyp_8134]
    refine schemes_curves_eq_of_ideal_scheme_lem_884 ((schemeDef_146 c₁ c₂).basicOpen g).ι (schemesCurvesDef_350 c₁ c₂)
      (schemesCurvesDef_190 c₁ c₂) (N[i]'hi) (N[i]'hi) ?_
    exact congrArg (fun J : (schemeDef_146 c₁ c₂).IdealSheafData =>
      J.comap ((schemeDef_146 c₁ c₂).basicOpen g).ι) key
  · have hcs := schemes_curves_eq_lem_3414 c₁ c₂
    simp only [Category.assoc] at hcs ⊢
    rw [hcs]
  · have h_step_hyp_47700 : idealIdealDef_2 k
          ((((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂) ≫ p)
          (A.comap (((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂)) μ
        = ((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).comap
            ((schemeDef_146 c₁ c₂).basicOpen g).ι := by
      simp only [schemes_curves_eq_of_ideal_lem_392]
      rw [schemes_curves_eq_of_ideal_scheme_lem_64 k p
        (((schemeDef_146 c₁ c₂).basicOpen g).ι ≫ schemesCurvesDef_350 c₁ c₂) (μ - 1) A]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [h_step_hyp_47700]
    obtain ⟨θ, hθ⟩ :=
      schemes_curves_eq_of_ideal_scheme_lem_568 ((schemeDef_146 c₁ c₂).basicOpen g).ι
        ((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂))
    have hsub : Set.range ⇑(((schemeDef_146 c₁ c₂).basicOpen g).ι).base ⊆
        (h_step_hyp_54378 : Set ↥(schemeDef_146 c₁ c₂)) := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      exact h_step_hyp_3412 hz
    have hrange := schemes_curves_subset_of_scheme_lem_18
      ((((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).comap
        ((schemeDef_146 c₁ c₂).basicOpen g).ι).subschemeι)
      ((schemeDef_146 c₁ c₂).basicOpen g).ι θ
      (((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι) hθ h_step_hyp_54378 hsub
    exact schemes_curves_eq_of_scheme_lem_572 _ _ _
      ((((idealIdealDef_2 k p A μ).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ⁻¹ᵁ h_step_hyp_54378).ι)
      θ (IsOpenImmersion.lift _ θ hrange) (schemesCurvesDef_350 c₁ c₂) (schemesCurvesDef_190 c₁ c₂)
      hθ (IsOpenImmersion.lift_fac _ θ hrange) h_step_hyp_6474

theorem schemes_curves_prop_of_ideal_scheme_lem_258 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : SchemesCurvesNs822 k p A μ)
    (h_step_hyp_11350 : ∀ x : P, idealIdealDef_62 A x ≤ (μ : ℕ∞))
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_step_hyp_45366 : SchemesCurvesNs108 p (H₁ :: N)) (h_step_hyp_32774 : SchemesCurvesNs108 p (H₂ :: N))
    (hadm₁ : SchemesCurvesNs646 k p A μ H₁)
    (hadm₂ : SchemesCurvesNs646 k p A μ H₂) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_finite_hyp_222 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ⇑g₁.base ∧
      IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@idealIdealDef_2 k _ _ V (g₁ ≫ p) h_finite_hyp_222 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@idealIdealDef_2 k _ _ V (g₁ ≫ p) h_finite_hyp_222 (A.comap g₁) μ).subschemeι ≫ g₂ :=
  scheme_exists_of_ideal_lem_10 k p A μ N H₁ H₂
    (fun pt matrix_linear_exists_lem_288 =>
      schemes_curves_nonempty_of_ideal_scheme_lem_2 k p A hμ hinv N H₁ H₂ h_step_hyp_45366 h_step_hyp_32774 hadm₁ hadm₂ pt matrix_linear_exists_lem_288)

end SchemesCurvesNs936
