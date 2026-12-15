import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SuppMemIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs470
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1204
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

abbrev schemesCurvesDef_650 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.injDef L f).scheme ⟶ T.scheme :=
  pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)

abbrev schemesCurvesDef_44 (T : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.injDef L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)

private theorem schemes_curves_eq_of_ideal_scheme_lem_522 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_978 {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : SchemesCurvesNs874 E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, SchemesCurvesNs874 E I M' N' → M = M' ∧ N = N') :
    IsIdealIdealExistsPred6 E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, SchemesCurvesNs874 E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : SchemesCurvesNs874 E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold IsIdealIdealExistsPred6 idealIdealDef_52
  rw [dif_pos hex]
  exact hNN.symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_1152 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    SchemesCurvesNs932.mk k A p I m E = SchemesCurvesNs932.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem schemes_curves_prop_lem_810 (F : SchemesCurvesNs54.{u}) (B : SchemesCurvesNs932.{u})
    {W U : SchemesCurvesNs932.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : SchemesCurvesNs566 g (F W).toSchemesCurvesNs174 (F B).toSchemesCurvesNs174) :
    SchemesCurvesNs566 g' (F U).toSchemesCurvesNs174 (F B).toSchemesCurvesNs174 := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem schemes_curves_eq_of_scheme_lem_476 {A B : Scheme.{u}} (e : A ≅ B) : schemeSchemeDef_8 A = schemeSchemeDef_8 B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [scheme_le_lem_16, scheme_le_lem_16]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem ideal_eq_of_scheme_lem_88 {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (SchemesCurvesNs932.mk k B s J m E).CoreArithmeticModelNs) :
    (SchemesCurvesNs932.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).CoreArithmeticModelNs := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.quasiCompact
  exact
    { charZero := h.charZero
      val_fld_6262 := inferInstance
      val_fld_2740 := schemes_curves_prop_of_ideal_scheme_lem_230 e J h.val_fld_2740
      one_le_mult := h.one_le_mult
      quasiCompact := inferInstance
      smooth := inferInstance
      val_fld_1686 := schemes_curves_eq_of_ideal_scheme_lem_560 s e E h.val_fld_1686 }

theorem schemes_curves_prop_of_scheme_lem_50 {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : IsIdealSchemeSchemeEqPred T g)
    (S : SchemesCurvesNs470 T g) :
    IsIdealSchemeSchemeEqPred S.idealDef S.left := by
  intro B b pB MatrixLinearNs1146 EB hvalid abelian_heights_eq_lem_1782 Q a b' hpb A y
  refine hg B (b ≫ S.IsPrimeCoeffLtPred) pB MatrixLinearNs1146 EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        val_fld_6262 := hvalid.val_fld_6262
        val_fld_2740 := hvalid.val_fld_2740
        one_le_mult := hT.one_le_mult
        quasiCompact := hvalid.quasiCompact
        smooth := hvalid.smooth
        val_fld_1686 := hvalid.val_fld_1686 }
  · rw [Category.assoc, S.prop_fld_1664]
    exact abelian_heights_eq_lem_1782
  · exact hpb.paste_vert S.isPullback

theorem schemes_curves_prop_of_scheme_lem_488 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    IsSchemePropPred20 T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.schemes_curves_prop_lem_1266
  obtain ⟨M, N, hMN⟩ := hG.prop_fld_1374 S.idealDef S.valid
  have hu1 : ∀ M' N' : S.scheme_fld_32.IdealSheafData,
      SchemesCurvesNs874 S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.prop_fld_678 S.idealDef S.valid M N M' N' hMN h'
  have h1 := ideal_eq_lem_294 S.left hMN
  have h_step_hyp_15910 : SchemesCurvesNs874 E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (schemes_curves_iff_of_ideal_lem_4 hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.scheme_fld_8.IdealSheafData,
      SchemesCurvesNs874 E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.prop_fld_678 (S.idealDef_120 k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' h_step_hyp_15910 h'
  rw [schemes_curves_eq_of_ideal_scheme_lem_978 h_step_hyp_15910 hu2, schemes_curves_eq_of_ideal_scheme_lem_978 hMN hu1]

theorem schemes_curves_prop_of_scheme_lem_654 (hG : SchemesCurvesNs656.{u}) (τ : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : IsIdealSchemeSchemeEqPred T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    IsSchemePropPred16 τ T g k' q := by
  intro S h_step_hyp_57186 E hE h_log_sum_le_hyp
  have : AlgebraicGeometry.Flat S.left := S.schemes_curves_prop_lem_1266
  exact schemes_curves_prop_of_ideal_scheme_lem_20 hG.val_fld_4510 τ S.idealDef S.scheme_fld_8 k'
    (S.top ≫ q) S.left E h_step_hyp_57186 hE.symm h_log_sum_le_hyp
    (fun B b pB abelian_heights_eq_lem_1782 MatrixLinearNs1146 EB core_arithmetic_eq_lem_15176 Q a b' hpb A z =>
      schemes_curves_prop_of_scheme_lem_50 hT hg S B b pB MatrixLinearNs1146 EB core_arithmetic_eq_lem_15176 abelian_heights_eq_lem_1782 Q a b' hpb A z)

namespace SchemesCurvesNs470

theorem schemes_curves_prop_lem_1346 {T : SchemesCurvesNs932.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : SchemesCurvesNs470 T (schemesCurvesDef_650 T L f)) :
    IsPullback S.left (S.top ≫ schemesCurvesDef_44 T L f) S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  rw [S.prop_fld_1664] at h
  exact h

end SchemesCurvesNs470

theorem schemes_curves_prop_lem_50 (hG : SchemesCurvesNs656.{u}) (n : ℕ)
    (F h_step_hyp_10098 : SchemesCurvesNs54.{u}) (hF : SchemesCurvesNs436 (fun d => d ≤ n) F h_step_hyp_10098)
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    IsSchemePropPred28 F n T (schemesCurvesDef_650 T L f) L (schemesCurvesDef_44 T L f) := by
  intro S h_step_hyp_30152 E hE hV hd
  have h_step_hyp_43962 : IsIdealSchemeSchemeEqPred T (schemesCurvesDef_650 T L f) :=
    schemes_curves_prop_lem_426 hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ schemesCurvesDef_44 T L f) S.schemesCurvesDef_52
      (schemesCurvesDef_646 T.base L f) := SchemesCurvesNs470.schemes_curves_prop_lem_1346 S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.scheme_fld_8 ≅ pullback S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f),
        e.hom ≫ pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) =
            S.top ≫ schemesCurvesDef_44 T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have h_step_hyp_63092 : e.inv ≫ S.left = pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have h_step_hyp_15486 : e.inv ≫ (S.top ≫ schemesCurvesDef_44 T L f) =
      pullback.snd S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have h_step_hyp_38732 : ∀ A : S.scheme_fld_32.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, h_step_hyp_63092]
  have h_ideal_norm_ideal_le_hyp_10 : (S.ideal.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by simp
    rw [h, hfst]
  have h_eq_hyp_6848 : ∀ l : List S.scheme_fld_32.IdealSheafData,
      List.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.scheme_fld_32.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.scheme_fld_32.IdealSheafData =>
            D.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, h_step_hyp_38732 a]
  have h_step_hyp_4780 : ∀ l : List S.scheme_fld_8.IdealSheafData,
      List.map (fun D : (pullback S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, schemes_curves_eq_of_ideal_scheme_lem_522 e a]
  have h_step_hyp_34806 : S.idealDef.dim ≤ n := le_trans S.dim_le hdim
  have h_step_hyp_50680 : S.idealDef.IsSchemesCurvesIffPred20 := (SchemesCurvesNs932.schemes_curves_le_lem_36 _).mpr h_step_hyp_30152
  have h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (S.idealDef.injDef L f).boundary
      (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv)) := by
    have h := SchemesCurvesNs932.SchemesCurvesNs256.map (fun D => D.comap e.inv) (by simp) hE
    rw [h_eq_hyp_6848] at h
    exact h
  have h0 := ideal_eq_of_scheme_lem_88 (k := L) e.symm (S.top ≫ schemesCurvesDef_44 T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [h_step_hyp_15486, h_step_hyp_38732 S.ideal] at h0
  have h_mvpoly_poly_hyp_94 : ((S.idealDef.injDef L f).idealDef_138
      (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).CoreArithmeticModelNs := h0
  have h_le_hyp_68 : ((S.idealDef.injDef L f).idealDef_138
      (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : schemeSchemeDef_8 S.scheme_fld_8 = schemeSchemeDef_8 (pullback S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
      schemes_curves_eq_of_scheme_lem_476 e
    show schemeSchemeDef_8 (pullback S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have h_step_hyp_46958 : ∀ y : ↥(pullback S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)),
      idealIdealDef_62 (S.ideal.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.schemes_curves_le_lem_376 hT h_step_hyp_43962 h_step_hyp_30152 (e.inv y)
    have h3 : idealIdealDef_62 ((S.ideal.comap S.left).comap e.symm.hom) y
        = idealIdealDef_62 (S.ideal.comap S.left) (e.symm.hom y) :=
      schemes_curves_eq_of_ideal_scheme_lem_672 e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [h_step_hyp_38732 S.ideal] at h3
    rw [h3]
    exact hy
  have h_step_hyp_47010 : ((S.idealDef.injDef L f).idealDef_138
      (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 _).mpr h_step_hyp_46958
  have analyticMatrixDef := hF.base_change S.idealDef S.valid h_step_hyp_34806 h_step_hyp_50680 L f
    (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv)) h_step_hyp_35208 h_mvpoly_poly_hyp_94 h_le_hyp_68 h_step_hyp_47010
  have h_eq_hyp_6180 : ((((S.idealDef.injDef L f).idealDef_138
        (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).schemeDef_36
        S.scheme_fld_8 (S.top ≫ schemesCurvesDef_44 T L f) e.hom).idealDef_138 E)
      = S.idealDef_120 L (schemesCurvesDef_44 T L f) E :=
    schemes_curves_eq_of_ideal_scheme_lem_1152 rfl h_ideal_norm_ideal_le_hyp_10 rfl rfl
  have h_step_hyp_46500 : SchemesCurvesNs932.SchemesCurvesNs256
      ((((S.idealDef.injDef L f).idealDef_138
        (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).schemeDef_36
        S.scheme_fld_8 (S.top ≫ schemesCurvesDef_44 T L f) e.hom)).boundary E := by
    show SchemesCurvesNs932.SchemesCurvesNs256
      (List.map (fun D : (pullback S.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))) E
    rw [h_step_hyp_4780]
    exact SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 E
  have h_step_hyp_22702 : (((((S.idealDef.injDef L f).idealDef_138
        (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).schemeDef_36
        S.scheme_fld_8 (S.top ≫ schemesCurvesDef_44 T L f) e.hom)).idealDef_138 E).CoreArithmeticModelNs := by
    rw [h_eq_hyp_6180]
    exact hV
  have h_le_hyp_4380 : (((((S.idealDef.injDef L f).idealDef_138
        (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).schemeDef_36
        S.scheme_fld_8 (S.top ≫ schemesCurvesDef_44 T L f) e.hom)).idealDef_138 E).dim ≤ n := hd
  have h_step_hyp_5576 : (((((S.idealDef.injDef L f).idealDef_138
        (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv))).schemeDef_36
        S.scheme_fld_8 (S.top ≫ schemesCurvesDef_44 T L f) e.hom)).idealDef_138 E).IsSchemesCurvesIffPred20 := by
    rw [h_eq_hyp_6180]
    exact (SchemesCurvesNs932.schemes_curves_le_lem_36 _).mpr
      (fun y => S.schemes_curves_le_lem_376 hT h_step_hyp_43962 h_step_hyp_30152 y)
  have h_step_hyp_34724 : AlgebraicGeometry.Smooth e.hom := inferInstance
  have h_surj_hyp_36 : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @SchemesCurvesNs436.val_fld_3690 (fun d => d ≤ n) F h_step_hyp_10098 hF
    ((S.idealDef.injDef L f).idealDef_138
      (E.map (fun D : S.scheme_fld_8.IdealSheafData => D.comap e.inv)))
    h_mvpoly_poly_hyp_94 h_le_hyp_68 h_step_hyp_47010 S.scheme_fld_8 (S.top ≫ schemesCurvesDef_44 T L f) e.hom h_step_hyp_34724 h_surj_hyp_36 hsnd E h_step_hyp_46500
    h_step_hyp_22702 h_le_hyp_4380 h_step_hyp_5576
  have hres := analyticMatrixDef.schemes_curves_prop_of_surj_scheme_lem_6 hstrict
  rw [hfst] at hres
  exact schemes_curves_prop_lem_810 F S.idealDef h_eq_hyp_6180 S.left S.left HEq.rfl hres

theorem schemes_curves_prop_lem_640 (hG : SchemesCurvesNs656.{u}) (τ : IdealSchemeStruct56.{u}) (n : ℕ)
    (F h_step_hyp_10098 : SchemesCurvesNs54.{u}) (hF : SchemesCurvesNs436 (fun d => d ≤ n) F h_step_hyp_10098)
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    SchemeStruct62 τ F n T (schemesCurvesDef_650 T L f) L (schemesCurvesDef_44 T L f) := by
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (schemesCurvesDef_650 T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)))
  exact ⟨schemes_curves_prop_lem_50 hG n F h_step_hyp_10098 hF T hT hdim L f, matrix_linear_exists_of_mvpoly_poly_lem_80,
    schemes_curves_prop_of_scheme_lem_654 hG τ T hT (schemesCurvesDef_650 T L f)
      (schemes_curves_prop_lem_426 hG T hT L f) L (schemesCurvesDef_44 T L f),
    schemes_curves_prop_of_scheme_lem_488 hG T (schemesCurvesDef_650 T L f) L (schemesCurvesDef_44 T L f),
    schemes_curves_prop_lem_426 hG T hT L f⟩

end SchemesCurvesNs936

end
