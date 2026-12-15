import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq106
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IdealSchemeStruct14 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    SchemesCurvesNs646 k p A μ H →
      SchemesCurvesNs646 k (q ≫ p) (A.comap q) μ (H.comap q)

namespace SchemesCurvesNs106

private theorem schemes_curves_prop_of_scheme_lem_162 {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem schemes_curves_prop_of_scheme_lem_28 {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem schemes_curves_prop_of_scheme_lem_80 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem ideal_eq_of_scheme_lem_72 {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem schemes_curves_prop_of_ideal_lem_276 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56)
    {S₁ S₂ : SchemesCurvesNs932.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (SchemesCurvesNs346.idealDef_50 hinv T rc S₁ H₁).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T rc S₂ H₂).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  subst hS
  have h_zmod_eq_hyp_14 : H₁ = H₂ := eq_of_heq hH
  subst h_zmod_eq_hyp_14
  rfl

private theorem ideal_eq_of_scheme_lem_58 (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (S' : SchemesCurvesNs932.{u})
    (hV : S'.CoreArithmeticModelNs) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.schemesCurvesDef_52)) :
    SchemesCurvesNs108 (f ≫ S'.schemesCurvesDef_52)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := core_arithmetic_prop_lem_2620.scheme_fld_14 S' hV Y (f ≫ S'.schemesCurvesDef_52) f rfl
  have hs : (S'.schemeDef_36 Y (f ≫ S'.schemesCurvesDef_52) f).schemesCurvesDef_52 = f ≫ S'.schemesCurvesDef_52 :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_912 S' Y (f ≫ S'.schemesCurvesDef_52) f
  have hb : (S'.schemeDef_36 Y (f ≫ S'.schemesCurvesDef_52) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 S' Y (f ≫ S'.schemesCurvesDef_52) f
  have h_step_hyp_59650 := hpb.val_fld_1686
  rw [hs, hb] at h_step_hyp_59650
  exact h_step_hyp_59650

private theorem schemes_curves_prop_lem_634 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (matrix_eq_lem_588 : SchemesCurvesNs384.IdealSchemeStruct6.{u}) (h_step_hyp_25030 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim)
    (S : SchemesCurvesNs932.{u}) (h_mem_hyp_4116 : S.CoreArithmeticModelNs)
    (h_mem_hyp_3486 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_le_hyp_3984 : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (h_step_hyp_29868 : AlgebraicGeometry.Smooth q) (h_step_hyp_23892 : AlgebraicGeometry.Flat q)
    (h_surj_hyp_78 : AlgebraicGeometry.Surjective q) (h_step_hyp_5180 : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.schemesCurvesDef_52)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.schemesCurvesDef_52)]
    (H' : X'.IdealSheafData)
    (h_step_hyp_32942 : SchemesCurvesNs646 S.base (q ≫ S.schemesCurvesDef_52) (S.ideal.comap q) S.mult H')
    (h_step_hyp_952 : SchemesCurvesNs108 (q ≫ S.schemesCurvesDef_52) [H']) :
    SchemesCurvesNs138 q
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
        (SchemesCurvesNs182.schemeDef_170 S q) H').schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have := h_step_hyp_29868
  have := h_step_hyp_23892
  have := h_surj_hyp_78
  have := h_step_hyp_5180
  have h_le_hyp_12420 : AlgebraicGeometry.IsNoetherian S.scheme := h_mem_hyp_4116.schemes_curves_eq_lem_40
  have h_step_hyp_33768 : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (SchemesCurvesNs182.schemeDef_170 S q).CoreArithmeticModelNs :=
    core_arithmetic_prop_lem_2620.scheme_fld_14 S h_mem_hyp_4116 X' (q ≫ S.schemesCurvesDef_52) q rfl
  have h_le_hyp_68 : (SchemesCurvesNs182.schemeDef_170 S q).dim ≤ T.dim :=
    le_trans (core_arithmetic_prop_lem_2620.schemes_curves_le_of_scheme_lem_70 X' S.scheme q h_mem_hyp_4116.schemes_curves_lt_lem_116) h_le_hyp_3984
  refine SchemesCurvesNs384.schemes_curves_prop_of_ideal_lem_294 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 matrix_eq_lem_588 h_step_hyp_25030 hinv P hmono A B hspec T h_step_hyp_50318
    S h_mem_hyp_4116 h_mem_hyp_3486 h_le_hyp_3984 H hH h_step_hyp_41032 q hV' h_le_hyp_68 H' ?_ ?_
  · intro _inst
    exact h_step_hyp_32942
  · exact h_step_hyp_952

private theorem schemes_curves_prop_lem_178 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (matrix_eq_lem_588 : SchemesCurvesNs384.IdealSchemeStruct6.{u}) (h_step_hyp_25030 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim)
    (S : SchemesCurvesNs932.{u}) (h_mem_hyp_4116 : S.CoreArithmeticModelNs)
    (h_mem_hyp_3486 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_le_hyp_3984 : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (h_step_hyp_20422 : AlgebraicGeometry.Etale g) (h_step_hyp_2946 : AlgebraicGeometry.Smooth g)
    (h_step_hyp_28934 : AlgebraicGeometry.Flat g) (h_surj_hyp_58 : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.schemesCurvesDef_52 = g ≫ φ)
    (h_ideal_hyp_38 : T.scheme.IdealSheafData) (hgi : S.ideal = h_ideal_hyp_38.comap g)
    (h_ideal_hyp_128 : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) h_ideal_hyp_128)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H]) :
    ∃ d : SchemesCurvesNs430 T.scheme,
      SchemesCurvesNs138 g
        (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174
        d.schemesCurvesDef_28 := by
  classical
  have := h_mem_hyp_4116.charZero
  have := h_mem_hyp_4116.smooth
  have := h_mem_hyp_4116.val_fld_6262
  have := h_mem_hyp_4116.quasiCompact
  have := h_step_hyp_20422
  have := h_step_hyp_2946
  have := h_step_hyp_28934
  have := h_surj_hyp_58
  have h_le_hyp_12420 : AlgebraicGeometry.IsNoetherian S.scheme := h_mem_hyp_4116.schemes_curves_eq_lem_40
  have h_step_hyp_386 : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have h_step_hyp_34700 : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_step_hyp_1348 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.schemesCurvesDef_52 = b ≫ S.schemesCurvesDef_52 := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have h_step_hyp_7746 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : h_ideal_hyp_38.comap (a ≫ g) = h_ideal_hyp_38.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have h_step_hyp_62814 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact ideal_eq_of_scheme_lem_72 a b g hab h_ideal_hyp_128
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      SchemesCurvesNs182.schemeDef_170 S a = SchemesCurvesNs182.schemeDef_170 S b := by
    intro W a b hab
    simp only [SchemesCurvesNs182.schemeDef_170, SchemesCurvesNs932.schemeDef_36]
    rw [h_step_hyp_1348 W a b hab, h_step_hyp_7746 W a b hab, h_step_hyp_62814 W a b hab]
  have h_step_hyp_33650 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    schemes_curves_prop_of_scheme_lem_162 g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_hyp_10058 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    schemes_curves_prop_of_scheme_lem_28 g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_hyp_45412 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    schemes_curves_prop_of_scheme_lem_162 g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_hyp_3802 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    schemes_curves_prop_of_scheme_lem_28 g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_surj_hyp_30 : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    schemes_curves_prop_of_scheme_lem_162 g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_surj_hyp_42 : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    schemes_curves_prop_of_scheme_lem_28 g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_hyp_50344 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    schemes_curves_prop_of_scheme_lem_162 g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_hyp_42358 : AlgebraicGeometry.Flat (pullback.snd g g) :=
    schemes_curves_prop_of_scheme_lem_28 g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_hyp_9322 : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    schemes_curves_prop_of_scheme_lem_162 g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_le_hyp_5894 : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    schemes_curves_prop_of_scheme_lem_28 g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_step_hyp_14730 : AlgebraicGeometry.Smooth (pullback.fst g g) := h_step_hyp_45412
  have h_step_hyp_2740 : AlgebraicGeometry.Smooth (pullback.snd g g) := h_step_hyp_3802
  have h_step_hyp_40572 : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.schemesCurvesDef_52) :=
    schemes_curves_prop_of_scheme_lem_80 (pullback.fst g g) S.schemesCurvesDef_52
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_step_hyp_37274 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.schemesCurvesDef_52) :=
    schemes_curves_prop_of_scheme_lem_80 (pullback.snd g g) S.schemesCurvesDef_52
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_finite_hyp_142 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.schemesCurvesDef_52) :=
    schemes_curves_prop_of_scheme_lem_80 (pullback.fst g g) S.schemesCurvesDef_52
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_finite_hyp_18 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.schemesCurvesDef_52) :=
    schemes_curves_prop_of_scheme_lem_80 (pullback.snd g g) S.schemesCurvesDef_52
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_diff_on_diff_eventually_hyp : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have h_step_hyp_11072 : pullback.snd g g ≫ S.schemesCurvesDef_52 = pullback.fst g g ≫ S.schemesCurvesDef_52 :=
    h_step_hyp_1348 (pullback g g) (pullback.snd g g) (pullback.fst g g) h_diff_on_diff_eventually_hyp
  have h_ideal_norm_ideal_le_hyp_10 : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    h_step_hyp_7746 (pullback g g) (pullback.snd g g) (pullback.fst g g) h_diff_on_diff_eventually_hyp
  have h_step_hyp_40160 : SchemesCurvesNs182.schemeDef_170 S (pullback.snd g g)
      = SchemesCurvesNs182.schemeDef_170 S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) h_diff_on_diff_eventually_hyp
  have h_step_hyp_54964 : SchemesCurvesNs646 S.base (pullback.fst g g ≫ S.schemesCurvesDef_52)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    h_step_hyp_25030 S.base S.scheme S.schemesCurvesDef_52 (pullback g g) (pullback.fst g g) S.ideal S.mult
      h_mem_hyp_4116.one_le_mult H hH
  have h_step_hyp_11334 : SchemesCurvesNs646 S.base (pullback.snd g g ≫ S.schemesCurvesDef_52)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    schemes_curves_prop_of_ideal_scheme_lem_226 S.base h_step_hyp_11072.symm h_ideal_norm_ideal_le_hyp_10.symm rfl h_step_hyp_54964
  have h_step_hyp_15584 : (S.idealDef_138 [H]).CoreArithmeticModelNs :=
    { charZero := h_mem_hyp_4116.charZero
      val_fld_6262 := h_mem_hyp_4116.val_fld_6262
      val_fld_2740 := h_mem_hyp_4116.val_fld_2740
      one_le_mult := h_mem_hyp_4116.one_le_mult
      quasiCompact := h_mem_hyp_4116.quasiCompact
      smooth := h_mem_hyp_4116.smooth
      val_fld_1686 := h_step_hyp_41032 }
  have h_step_hyp_20950 : SchemesCurvesNs108 (pullback.fst g g ≫ S.schemesCurvesDef_52) [H.comap (pullback.fst g g)] :=
    ideal_eq_of_scheme_lem_58 core_arithmetic_prop_lem_2620 (S.idealDef_138 [H]) h_step_hyp_15584 (pullback.fst g g) h_step_hyp_45412 h_step_hyp_40572
  have h_step_hyp_45352 : SchemesCurvesNs108 (pullback.snd g g ≫ S.schemesCurvesDef_52) [H.comap (pullback.fst g g)] := by
    rw [h_step_hyp_11072]
    exact h_step_hyp_20950
  have hs1 := schemes_curves_prop_lem_634 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 matrix_eq_lem_588 h_step_hyp_25030 hinv P hmono A B hspec T h_step_hyp_50318
    S h_mem_hyp_4116 h_mem_hyp_3486 h_le_hyp_3984 H hH h_step_hyp_41032 (pullback.fst g g) h_step_hyp_45412 h_step_hyp_50344 h_surj_hyp_30 h_step_hyp_33650
    (H.comap (pullback.fst g g)) h_step_hyp_54964 h_step_hyp_20950
  have det_eq_lem_132 := schemes_curves_prop_lem_634 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 matrix_eq_lem_588 h_step_hyp_25030 hinv P hmono A B hspec T h_step_hyp_50318
    S h_mem_hyp_4116 h_mem_hyp_3486 h_le_hyp_3984 H hH h_step_hyp_41032 (pullback.snd g g) h_step_hyp_3802 h_step_hyp_42358 h_surj_hyp_42 h_step_hyp_10058
    (H.comap (pullback.fst g g)) h_step_hyp_11334 h_step_hyp_45352
  have hseq : (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
        (SchemesCurvesNs182.schemeDef_170 S (pullback.snd g g))
        (H.comap (pullback.fst g g))).schemesCurvesDef_138.toSchemesCurvesNs174
      = (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
        (SchemesCurvesNs182.schemeDef_170 S (pullback.fst g g))
        (H.comap (pullback.fst g g))).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    eq_of_heq (schemes_curves_prop_of_ideal_lem_276 hinv T (fun S' _ i => A i S') h_step_hyp_40160
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have h_step_hyp_5602 : SchemesCurvesNs138 (pullback.snd g g)
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
        (SchemesCurvesNs182.schemeDef_170 S (pullback.fst g g))
        (H.comap (pullback.fst g g))).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174 := by
    rw [← hseq]
    exact det_eq_lem_132
  have h_step_hyp_2062 : SchemesCurvesNs138 (pullback.fst g g)
      ((SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
          S H).schemesCurvesDef_138.toSchemesCurvesNs174.schemeDef_66 (pullback.fst g g))
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    schemes_curves_prop_of_scheme_lem_712 _ _
  have h_step_hyp_37548 : SchemesCurvesNs138 (pullback.snd g g)
      ((SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
          S H).schemesCurvesDef_138.toSchemesCurvesNs174.schemeDef_66 (pullback.snd g g))
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    schemes_curves_prop_of_scheme_lem_712 _ _
  have e1 := h_step_hyp_2062.convex_measure_mem_lem_14 hs1
  have e2 := h_step_hyp_37548.convex_measure_mem_lem_14 h_step_hyp_5602
  obtain ⟨s, hs⟩ := schemes_curves_prop_of_scheme_lem_440 g
    (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174
    (e1.trans e2.symm)
  exact ⟨SchemesCurvesNs430.schemesCurvesDef_538 s, hs.schemes_curves_prop_of_scheme_lem_594 (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 s).symm⟩

theorem schemes_curves_prop_lem_682
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (matrix_eq_lem_588 : SchemesCurvesNs384.IdealSchemeStruct6.{u})
    (h_step_hyp_25030 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    ∃ d : SchemesCurvesNs430 T.scheme,
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28
        d.schemesCurvesDef_28 := by
  classical
  obtain ⟨d, hd⟩ :=
    schemes_curves_prop_lem_178 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 matrix_eq_lem_588 h_step_hyp_25030 hinv P hmono A B hspec
      T h.val_fld_4430
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (SchemesCurvesNs246.schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h)
      (SchemesCurvesNs246.schemes_curves_le_lem_210 h_eq_hyp_2502 P T h)
      (h_eq_hyp_2502.schemes_curves_le_lem_278 T h.valid)
      (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (SchemesCurvesNs504.schemes_curves_prop_lem_812 T h.valid)
      (SchemesCurvesNs504.schemes_curves_prop_lem_552 T h.valid)
      (SchemesCurvesNs504.schemes_curves_prop_lem_1234 T h.valid)
      (SchemesCurvesNs504.surj_prop_lem_26 T h.valid (h_eq_hyp_2502.val_fld_6400 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544))
      T.schemesCurvesDef_52 rfl
      (SchemesCurvesNs504.IsIdealIdealLePred T h.valid) rfl
      T.boundary rfl
      (SchemesCurvesNs504.idealDef_108 T h.valid)
      (by
        intro _inst
        exact SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P T h)
      (SchemesCurvesNs246.schemes_curves_prop_lem_562 h_eq_hyp_2502 P T h)
  have hcs : SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
      = SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S')
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
          (SchemesCurvesNs504.idealDef_108 T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← SchemesCurvesDataNs.schemes_curves_eq_lem_406]
  exact hd

end SchemesCurvesNs106

end SchemesCurvesNs936

end
