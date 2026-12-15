import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.OpensClosedScheme38
import Reductions.SchemesCurves.AlgebraicGeometryBijScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def idealIdealSchemeDef_18 {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    X.IdealSheafData :=
  (Scheme.Opens.ι W ≫ Z.subschemeι).ker

theorem scheme_eq_of_ideal_lem_22 {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    idealIdealSchemeDef_18 Z W = (Scheme.Opens.ι W ≫ Z.subschemeι).ker := rfl

theorem supp_eq_of_ideal_closed_lem_4 {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (hW : IsClosed (W : Set Z.subscheme)) :
    ((idealIdealSchemeDef_18 Z W).support : Set X) = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
  have h_step_hyp_59036 : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_step_hyp_22330 : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_step_hyp_53380 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine h_step_hyp_59036.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_step_hyp_22330]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  have hcomp : ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base ∘ ⇑(Scheme.Opens.ι W).base := rfl
  have hrange : Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
    rw [hcomp, Set.range_comp, h_step_hyp_22330]
  rw [scheme_eq_of_ideal_lem_22, Scheme.Hom.support_ker]
  show closure (Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base)
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  rw [hrange]
  exact hclosed.closure_eq

private theorem scheme_eq_of_ideal_closed_lem_10 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    ∃ e : W.toScheme ⟶ (idealIdealSchemeDef_18 Z W).subscheme, IsIso e ∧
      e ≫ (idealIdealSchemeDef_18 Z W).subschemeι = Scheme.Opens.ι W ≫ Z.subschemeι := by
  have : IsClosedImmersion (Scheme.Opens.ι W) := W.closed_prop_of_scheme_lem_38 hW
  have : IsClosedImmersion (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have det_exists_lem_30 : (Scheme.Opens.ι W ≫ Z.subschemeι).ker = (idealIdealSchemeDef_18 Z W).subschemeι.ker :=
    (Scheme.IdealSheafData.ker_subschemeι (idealIdealSchemeDef_18 Z W)).symm
  refine ⟨IsClosedImmersion.lift (idealIdealSchemeDef_18 Z W).subschemeι
      (Scheme.Opens.ι W ≫ Z.subschemeι) (le_of_eq det_exists_lem_30.symm), ?_,
    IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (Scheme.Opens.ι W ≫ Z.subschemeι)
    (idealIdealSchemeDef_18 Z W).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) det_exists_lem_30

theorem schemes_curves_prop_of_ideal_closed_lem_36 {X S : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (g : X ⟶ S)
    [Smooth (Z.subschemeι ≫ g)] :
    Smooth ((idealIdealSchemeDef_18 Z W).subschemeι ≫ g) := by
  obtain ⟨e, he, hfac⟩ := scheme_eq_of_ideal_closed_lem_10 Z W hW
  have := he
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth (Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  have h_mem_hyp_894 : inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g
      = (idealIdealSchemeDef_18 Z W).subschemeι ≫ g := by
    rw [← Category.assoc (Scheme.Opens.ι W) Z.subschemeι g, ← hfac, Category.assoc,
      IsIso.inv_hom_id_assoc]
  have key : Smooth (inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  rwa [h_mem_hyp_894] at key

private theorem schemes_curves_eq_of_ideal_scheme_lem_80 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    I.comap f = (Limits.pullback.fst f I.subschemeι).ker := rfl

private theorem scheme_dvd_of_ideal_lem {T : Scheme.{u}} (K : T.IdealSheafData)
    (V : T.Opens) : K.comap (Scheme.Opens.ι V) = (K.subschemeι ∣_ V).ker := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  rw [schemes_curves_eq_of_ideal_scheme_lem_80, ← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem scheme_eq_lem_354 {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_eq_right.mpr ?_
  intro x hx
  show x ∈ Set.range ⇑(Scheme.Opens.ι V).base
  rw [Scheme.Opens.range_ι]
  exact h hx

private theorem inj_scheme_prop_lem {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Function.Injective (CommRingCat.Hom.hom ((Scheme.Opens.ι V).app O)) := by
  have hb := AlgebraicGeometry.IsOpenImmersion.bij_scheme_prop_lem (Scheme.Opens.ι V) O
    (Scheme.Opens.ι V ⁻¹ᵁ O) le_rfl (scheme_eq_lem_354 V O h)
  rw [Scheme.Hom.app_eq_appLE]
  exact hb.1

private theorem ideal_scheme_dvd_lem {Y T : Scheme.{u}} (m : Y ⟶ T) (V : T.Opens)
    (P : V.toScheme.affineOpens)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) :
    RingHom.ker (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
      = Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V)
            (Scheme.Opens.ι V ''ᵁ P.1) P.1 e))
          (RingHom.ker (CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1)))) := by
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have h_eq_hyp_7118 : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have h_le_hyp_10380 : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le ..
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => h_le_hyp_10380 hx
  have h_step_hyp_6472 : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [h_eq_hyp_7118]
    exact scheme_eq_lem_354 (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := AlgebraicGeometry.IsOpenImmersion.bij_scheme_prop_lem (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (AlgebraicGeometry.IsOpenImmersion.bij_scheme_prop_lem
    (Scheme.Opens.ι (m ⁻¹ᵁ V)) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1))
    ((m ∣_ V) ⁻¹ᵁ P.1) h_eq_hyp_7118.le h_step_hyp_6472).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_eq_hyp_7118.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl h_eq_hyp_7118.le]
    exact AlgebraicGeometry.Scheme.Hom.schemes_curves_eq_of_scheme_lem_354 (morphismRestrict_ι m V) _ _ _ _
  have h_step_hyp_18010 : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_eq_hyp_7118.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← h_step_hyp_18010 x, hy, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, h_step_hyp_18010 x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]

theorem schemes_curves_eq_of_ideal_closed_lem_2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : (Z.subschemeι ⁻¹ᵁ U) ≤ W) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_18 Z W) U = idealSchemeIdealDef_4 Z U := by
  have h_step_hyp_59036 : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_step_hyp_22330 : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_step_hyp_53380 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun V _ hVc => ?_⟩
    refine h_step_hyp_59036.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_step_hyp_22330]
    exact hVc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have h_step_hyp_12186 : QuasiCompact ((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U) := inferInstance
  have h_step_hyp_58196 : QuasiCompact (Z.subschemeι ∣_ U) := inferInstance
  rw [schemes_curves_eq_of_ideal_scheme_lem_962 (idealIdealSchemeDef_18 Z W) U, schemes_curves_eq_of_ideal_scheme_lem_962 Z U,
    scheme_dvd_of_ideal_lem (idealIdealSchemeDef_18 Z W) U,
    scheme_dvd_of_ideal_lem Z U]
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have h_step_hyp_42234 : IsAffineOpen (Scheme.Opens.ι U ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι U)
  have hpre : Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι U).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) := hpre.ge
  have h_le_hyp_1918 : (Scheme.Opens.ι U ''ᵁ P.1) ≤ U := Scheme.Opens.ι_image_le ..
  have hmono : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ (Z.subschemeι ⁻¹ᵁ U) :=
    fun x hx => h_le_hyp_1918 hx
  have h_step_hyp_18454 : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ W := le_trans hmono hU
  have h_scheme_eq_hyp_2 := inj_scheme_prop_lem W (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) h_step_hyp_18454
  have h_step_hyp_3196 : RingHom.ker (CommRingCat.Hom.hom
        ((idealIdealSchemeDef_18 Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    have h1 := AlgebraicGeometry.Scheme.Hom.ker_apply (idealIdealSchemeDef_18 Z W).subschemeι
      ⟨Scheme.Opens.ι U ''ᵁ P.1, h_step_hyp_42234⟩
    have h2 := AlgebraicGeometry.Scheme.Hom.ker_apply (Scheme.Opens.ι W ≫ Z.subschemeι)
      ⟨Scheme.Opens.ι U ''ᵁ P.1, h_step_hyp_42234⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at h1
    rw [← h1, ← h2, scheme_eq_of_ideal_lem_22]
  have h_eq_hyp_1326 : RingHom.ker (CommRingCat.Hom.hom
        ((idealIdealSchemeDef_18 Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    rw [h_step_hyp_3196]
    ext x
    have hfac : (CommRingCat.Hom.hom
          ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) x
        = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app
            (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1))))
          ((CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) x) := by
      show (CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1) ≫
        (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)))) x = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
    simp only [RingHom.mem_ker, hfac]
    constructor
    · intro hx
      exact h_scheme_eq_hyp_2 (hx.trans (map_zero _).symm)
    · intro hx
      exact (congrArg _ hx).trans (map_zero _)
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U) P,
    AlgebraicGeometry.Scheme.Hom.ker_apply (Z.subschemeι ∣_ U) P,
    ideal_scheme_dvd_lem (idealIdealSchemeDef_18 Z W).subschemeι U P e,
    ideal_scheme_dvd_lem Z.subschemeι U P e, h_eq_hyp_1326]

private theorem schemes_curves_prop_of_scheme_lem_396 {Y : Scheme.{u}} (V : Y.Opens)
    (hV : V = ⊥) : Subsingleton ↥(Y.presheaf.obj (Opposite.op V)) := by
  have h : CategoryTheory.Limits.IsTerminal (Y.presheaf.obj (Opposite.op V)) :=
    Y.sheaf.isTerminalOfEqEmpty hV
  exact CommRingCat.subsingleton_of_isTerminal h

theorem schemes_curves_eq_of_ideal_closed_lem_28 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_18 Z W) U = ⊤ := by
  have hnot : ∀ y : (idealIdealSchemeDef_18 Z W).subscheme,
      (idealIdealSchemeDef_18 Z W).subschemeι.base y ∉ U := by
    intro y hy
    have hmem : (idealIdealSchemeDef_18 Z W).subschemeι.base y ∈ ((idealIdealSchemeDef_18 Z W).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self y
    rw [supp_eq_of_ideal_closed_lem_4 Z W hW] at hmem
    obtain ⟨w, h_le_hyp_4532, hw⟩ := hmem
    refine hU w h_le_hyp_4532 ?_
    rw [hw]
    exact hy
  have hempty : ∀ _y : ((idealIdealSchemeDef_18 Z W).subschemeι ⁻¹ᵁ U).toScheme, False := by
    intro y
    have h1 : (Scheme.Opens.ι ((idealIdealSchemeDef_18 Z W).subschemeι ⁻¹ᵁ U)).base y ∈
        ((idealIdealSchemeDef_18 Z W).subschemeι ⁻¹ᵁ U : Set (idealIdealSchemeDef_18 Z W).subscheme) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self y
    exact hnot _ h1
  have h_step_hyp_54480 : ∀ O : (((idealIdealSchemeDef_18 Z W).subschemeι ⁻¹ᵁ U).toScheme).Opens, O = ⊥ := by
    intro O
    refine le_antisymm ?_ bot_le
    intro y _
    exact (hempty y).elim
  have h_step_hyp_36416 : QuasiCompact ((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U) := by
    refine ⟨fun O _ _ => ?_⟩
    have hE : (⇑((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U).base ⁻¹' O) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact hempty y
    rw [hE]
    exact isCompact_empty
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, scheme_dvd_of_ideal_lem (idealIdealSchemeDef_18 Z W) U]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have det_exists_lem_30 : RingHom.ker (CommRingCat.Hom.hom
      (((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U).app V.1)) = ⊤ := by
    have := schemes_curves_prop_of_scheme_lem_396
      (((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U) ⁻¹ᵁ V.1) (h_step_hyp_54480 _)
    rw [Ideal.eq_top_iff_one, RingHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((idealIdealSchemeDef_18 Z W).subschemeι ∣_ U) V, det_exists_lem_30]
  simp

theorem schemes_curves_le_of_ideal_scheme_lem_16 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (x : X)
    (hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ (Z.subschemeι ⁻¹ᵁ U) ≤ W := by
  have hind : Topology.IsInducing ⇑Z.subschemeι.base :=
    Z.subschemeι.isEmbedding.toIsInducing
  obtain ⟨t, ht, h_step_hyp_8640⟩ := hind.isOpen_iff.mp W.isOpen
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · have hwt : w ∈ ⇑Z.subschemeι.base ⁻¹' t := by
      rw [h_step_hyp_8640]
      exact hw
    exact hwt
  · intro y hy
    have hy' : y ∈ ⇑Z.subschemeι.base ⁻¹' t := hy
    rw [h_step_hyp_8640] at hy'
    exact hy'

theorem schemes_curves_mem_of_ideal_closed_lem_2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (x : X)
    (hx : x ∉ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U := by
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  refine ⟨⟨(⇑Z.subschemeι.base '' (W : Set Z.subscheme))ᶜ, hclosed.isOpen_compl⟩, hx, ?_⟩
  intro w hw hmem
  exact hmem ⟨w, hw, rfl⟩

private theorem scheme_eq_of_ideal_lem_32 {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (V : X.Opens) (hVW : (Z.subschemeι ⁻¹ᵁ V) ≤ W) :
    RingHom.ker (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V))
      = RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V)) := by
  have h_scheme_eq_hyp_2 := inj_scheme_prop_lem W (Z.subschemeι ⁻¹ᵁ V) hVW
  ext a
  have hfac : (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V)) a
      = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V)))
        ((CommRingCat.Hom.hom (Z.subschemeι.app V)) a) := by
    show (CommRingCat.Hom.hom (Z.subschemeι.app V ≫
      (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  simp only [RingHom.mem_ker, hfac]
  constructor
  · intro ha
    exact h_scheme_eq_hyp_2 (ha.trans (map_zero _).symm)
  · intro ha
    exact (congrArg _ ha).trans (map_zero _)

private theorem ideal_mem_of_scheme_lem_2 {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (s f : Γ(X, U.1)) (hf : f ∈ nonZeroDivisors Γ(X, U.1))
    (matrix_eq_zero_lem_168 : J.ideal U = Ideal.span {f}) :
    ∃ f' : Γ(X, X.basicOpen s), f' ∈ nonZeroDivisors Γ(X, X.basicOpen s) ∧
      J.ideal ⟨X.basicOpen s, U.2.basicOpen s⟩ = Ideal.span {f'} := by
  have mvpoly_poly_coeff_eq_lem_106 := J.map_ideal_basicOpen U s
  rw [matrix_eq_zero_lem_168, Ideal.map_span, Set.image_singleton] at mvpoly_poly_coeff_eq_lem_106
  have := U.2.isLocalization_basicOpen s
  refine ⟨_, ?_, mvpoly_poly_coeff_eq_lem_106.symm⟩
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(X, X.basicOpen s) hf

private theorem schemes_curves_eq_zero_of_scheme_lem_14 {Y : Scheme.{u}} (V : Y.Opens) (hV : V = ⊥) :
    (1 : Γ(Y, V)) = 0 := by
  have := schemes_curves_prop_of_scheme_lem_396 V hV
  exact Subsingleton.elim _ _

theorem schemes_curves_prop_of_ideal_closed_lem_38 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme))
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs714 Z) : SchemesCurvesNs714 (idealIdealSchemeDef_18 Z W) := by
  have h_step_hyp_59036 : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_step_hyp_22330 : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_step_hyp_53380 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine h_step_hyp_59036.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_step_hyp_22330]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have h_step_hyp_22144 : ∀ V : X.affineOpens, (Z.subschemeι ⁻¹ᵁ V.1) ≤ W →
      (idealIdealSchemeDef_18 Z W).ideal V = Z.ideal V := by
    intro V hVW
    have h2 : RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V.1)) = Z.ideal V := by
      rw [← AlgebraicGeometry.Scheme.Hom.ker_apply Z.subschemeι V,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [scheme_eq_of_ideal_lem_22, AlgebraicGeometry.Scheme.Hom.ker_apply, scheme_eq_of_ideal_lem_32 Z W V.1 hVW, h2]
  have h_step_hyp_54552 : ∀ V : X.affineOpens,
      ((Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ V.1) = ⊥ → (idealIdealSchemeDef_18 Z W).ideal V = ⊤ := by
    intro V hbot
    rw [scheme_eq_of_ideal_lem_22, AlgebraicGeometry.Scheme.Hom.ker_apply, Ideal.eq_top_iff_one,
      RingHom.mem_ker, map_one]
    exact schemes_curves_eq_zero_of_scheme_lem_14 _ hbot
  intro x
  by_cases hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨N, h_step_hyp_16150, h_abs_le_hyp_192⟩ := schemes_curves_le_of_ideal_scheme_lem_16 Z W x hx
    obtain ⟨U₁, f₁, h_step_hyp_15262, hf₁, h_step_hyp_6310⟩ := IsConvexMeasureExistsPred82 x
    have hU₁ : IsAffineOpen U₁.1 := U₁.2
    obtain ⟨s, hsN, hxs⟩ := hU₁.exists_basicOpen_le (⟨x, h_step_hyp_16150⟩ : ↥N) h_step_hyp_15262
    obtain ⟨f, hf, hZU⟩ := ideal_mem_of_scheme_lem_2 Z U₁ s f₁ hf₁ h_step_hyp_6310
    have hVW : (Z.subschemeι ⁻¹ᵁ (X.basicOpen s)) ≤ W := fun v core_arithmetic_eq_lem_15176 => h_abs_le_hyp_192 (hsN core_arithmetic_eq_lem_15176)
    refine ⟨⟨X.basicOpen s, hU₁.basicOpen s⟩, f, hxs, hf, ?_⟩
    exact (h_step_hyp_22144 ⟨X.basicOpen s, hU₁.basicOpen s⟩ hVW).trans hZU
  · obtain ⟨N, h_step_hyp_16150, h_step_hyp_8992⟩ := schemes_curves_mem_of_ideal_closed_lem_2 Z W hW x hx
    obtain ⟨U₀, h_step_hyp_38870⟩ : ∃ U₀ : X.affineOpens, x ∈ U₀.1 := by
      have hx' : x ∈ (⊤ : X.Opens) := Set.mem_univ x
      rw [← iSup_affineOpens_eq_top X] at hx'
      obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
      exact ⟨U₀, hU₀⟩
    have hU₀ : IsAffineOpen U₀.1 := U₀.2
    obtain ⟨s, hsN, hxs⟩ := hU₀.exists_basicOpen_le (⟨x, h_step_hyp_16150⟩ : ↥N) h_step_hyp_38870
    refine ⟨⟨X.basicOpen s, hU₀.basicOpen s⟩, 1, hxs, one_mem _, ?_⟩
    have hbot : (Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ (X.basicOpen s) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro w hw
      have core_arithmetic_exists_lem_718 : Z.subschemeι.base ((Scheme.Opens.ι W).base w) ∈ X.basicOpen s := hw
      have hmem : (Scheme.Opens.ι W).base w ∈ (W : Set Z.subscheme) := by
        rw [← Scheme.Opens.range_ι W]
        exact ⟨w, rfl⟩
      exact absurd (hsN core_arithmetic_exists_lem_718) (h_step_hyp_8992 _ hmem)
    rw [Ideal.span_singleton_one]
    exact h_step_hyp_54552 ⟨X.basicOpen s, hU₀.basicOpen s⟩ hbot

theorem closed_prop_of_ideal_lem_2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
  Z.subschemeι.isClosedEmbedding.isClosedMap _ hW

def IsAbsSchemeSchemeIffPred {Y : Scheme.{u}} (S : Set ↥Y) : Set ↥Y :=
  ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S}

theorem schemes_curves_iff_of_scheme_lem_4 {Y : Scheme.{u}} (S : Set ↥Y) (y : ↥Y) :
    y ∈ IsAbsSchemeSchemeIffPred S ↔ ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ T ⊆ S := by
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

def absSchemeSchemeDef {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) : Set ↥Y :=
  IsAbsSchemeSchemeIffPred (⇑f.base ⁻¹' S)

theorem abs_mem_of_scheme_lem_2 {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) :
    absSchemeSchemeDef f S = ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ ⇑f.base '' T ⊆ S} := by
  unfold absSchemeSchemeDef IsAbsSchemeSchemeIffPred
  apply congrArg Set.sUnion
  ext T
  simp only [Set.mem_ofPred_eq, Set.image_subset_iff]

theorem schemes_curves_iff_of_scheme_lem_24 {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) (y : ↥Y) :
    y ∈ absSchemeSchemeDef f S ↔
      ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ ⇑f.base '' T ⊆ S := by
  rw [abs_mem_of_scheme_lem_2]
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

private theorem schemes_curves_subset_of_scheme_lem_4
    {Y : Scheme.{u}} (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T)
    {T' : Set ↥Y} (hT' : T' ∈ irreducibleComponents ↥Y) {y z : ↥Y}
    (hz : z ∈ irreducibleComponent y) (h_mem_hyp_532 : z ∈ T') :
    irreducibleComponent y ⊆ T' := by
  have hCopen : IsOpen (irreducibleComponent y) :=
    hY _ (irreducibleComponent_mem_irreducibleComponents y)
  have h_closed_hyp_86 : IsClosed (irreducibleComponent y) := isClosed_irreducibleComponent
  have hsub : T' ⊆ irreducibleComponent y := by
    by_contra hcon
    obtain ⟨w, h_step_hyp_26446, h_step_hyp_59352⟩ := Set.not_subset.mp hcon
    obtain ⟨v, -, hv1, matrix_linear_eq_lem_4296⟩ := hT'.1.2 (irreducibleComponent y) (irreducibleComponent y)ᶜ
      hCopen h_closed_hyp_86.isOpen_compl ⟨z, h_mem_hyp_532, hz⟩ ⟨w, h_step_hyp_26446, h_step_hyp_59352⟩
    exact matrix_linear_eq_lem_4296 hv1
  exact hT'.2 isIrreducible_irreducibleComponent hsub

theorem schemes_curves_prop_of_scheme_lem_252 {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsClopen (IsAbsSchemeSchemeIffPred S) := by
  have hopen : IsOpen (IsAbsSchemeSchemeIffPred S) := by
    show IsOpen (⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S})
    exact isOpen_sUnion fun T hT => hY T hT.1
  have hclosed : IsClosed (IsAbsSchemeSchemeIffPred S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, ?_, hY _ (irreducibleComponent_mem_irreducibleComponents y),
      mem_irreducibleComponent⟩
    intro z hz h_step_hyp_3496
    obtain ⟨T', hT', h_mem_hyp_532, hTS⟩ := (schemes_curves_iff_of_scheme_lem_4 S z).mp h_step_hyp_3496
    exact hy ((schemes_curves_iff_of_scheme_lem_4 S y).mpr
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y,
        mem_irreducibleComponent,
        fun a ha => hTS (schemes_curves_subset_of_scheme_lem_4 hY hT' hz h_mem_hyp_532 ha)⟩)
  constructor <;> assumption

theorem schemes_curves_prop_of_scheme_lem_452 {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsOpen (IsAbsSchemeSchemeIffPred S) :=
  (schemes_curves_prop_of_scheme_lem_252 hY S).isOpen

theorem schemes_curves_prop_of_scheme_lem_172 {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsClopen (absSchemeSchemeDef f S) :=
  schemes_curves_prop_of_scheme_lem_252 hY _

theorem schemes_curves_prop_of_scheme_lem_492 {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsOpen (absSchemeSchemeDef f S) :=
  (schemes_curves_prop_of_scheme_lem_172 hY f S).isOpen

private theorem irred_mem_of_scheme_lem_10 {Y : Scheme.{u}} (x : ↥Y)
    (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set ↥Y, IsIrreducible G ∧ x ∈ G ∧
      ∀ S : Set ↥Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace ↥(Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous ⇑(Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range ⇑(Y.fromSpecStalk x).base = {y : ↥Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range ⇑(Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible (⇑(Y.fromSpecStalk x).base ''
        (Set.univ : Set ↥(Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ ↥(Spec (Y.presheaf.stalk x))).image _
        hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range ⇑(Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have h_step_hyp_30254 : closure ({ξ} : Set ↥Y) = closure S := hξ
    have h_mem_hyp_2404 : x ∈ closure ({ξ} : Set ↥Y) := by
      rw [h_step_hyp_30254]
      exact subset_closure hxS
    have h_mem_hyp_2520 : ξ ∈ Set.range ⇑(Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr h_mem_hyp_2404
    have h2 : closure ({ξ} : Set ↥Y) ⊆ closure (Set.range ⇑(Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr h_mem_hyp_2520)
    intro z hz
    apply h2
    rw [h_step_hyp_30254]
    exact subset_closure hz

private theorem irred_mem_lem_4 {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    (a : α) :
    ∃ W : Set α, IsOpen W ∧ a ∈ W ∧
      ∀ b ∈ W, ∃ C : Set α, IsIrreducible C ∧ a ∈ C ∧ b ∈ C := by
  have hfin : {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}.Finite :=
    Set.Finite.subset NoetherianSpace.finite_irreducibleComponents (fun C hC => hC.1)
  have polynomial_rings_eq_lem_148 : IsClosed (⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C) :=
    hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  refine ⟨(⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C)ᶜ,
    polynomial_rings_eq_lem_148.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨C, hC, matrix_linear_eq_lem_13314⟩ := Set.mem_iUnion₂.mp hmem
    exact hC.2 matrix_linear_eq_lem_13314
  · intro b hb
    refine ⟨irreducibleComponent b, isIrreducible_irreducibleComponent, ?_,
      mem_irreducibleComponent⟩
    by_contra hnot
    exact hb (Set.mem_iUnion₂.mpr ⟨irreducibleComponent b,
      ⟨irreducibleComponent_mem_irreducibleComponents b, hnot⟩, mem_irreducibleComponent⟩)

theorem schemes_curves_prop_of_scheme_lem_118 {Y : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (T : Set ↥Y) (hT : T ∈ irreducibleComponents ↥Y) : IsOpen T := by
  rw [isOpen_iff_forall_mem_open]
  intro x h_step_hyp_16180
  obtain ⟨G, h_step_hyp_39506, h_step_hyp_56972, h_step_hyp_44894⟩ :=
    irred_mem_of_scheme_lem_10 x (schemes_curves_prop_of_scheme_lem_120 p x)
  have h_step_hyp_14776 : G ⊆ T := hT.2 h_step_hyp_39506 (h_step_hyp_44894 T hT.1 h_step_hyp_16180)
  obtain ⟨U, hxU⟩ : ∃ U : Y.affineOpens, x ∈ U.1 := by
    have hx' : x ∈ (⊤ : Y.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top Y] at hx'
    obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
    exact ⟨U₀, hU₀⟩
  have : IsNoetherianRing (Y.presheaf.obj (Opposite.op (U.1 : Y.Opens))) :=
    IsLocallyNoetherian.component_noetherian U
  have hns : NoetherianSpace (U.1 : Set ↥Y) :=
    AlgebraicGeometry.noetherianSpace_of_isAffineOpen U.1 U.2
  have h_eq_hyp_1782 : x ∈ (U.1 : Set ↥Y) := hxU
  obtain ⟨W, h_step_hyp_44176, hxW, h_step_hyp_26438⟩ := irred_mem_lem_4 (⟨x, h_eq_hyp_1782⟩ : ↥(U.1 : Set ↥Y))
  have hUopen : IsOpen (U.1 : Set ↥Y) := U.1.2
  refine ⟨(Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' W, ?_,
    hUopen.isOpenMap_subtype_val W h_step_hyp_44176, ⟨⟨x, h_eq_hyp_1782⟩, hxW, rfl⟩⟩
  rintro y ⟨y', hy', rfl⟩
  obtain ⟨C, h_step_hyp_45642, hxC, h_step_hyp_36306⟩ := h_step_hyp_26438 y' hy'
  have h_step_hyp_6472 : IsIrreducible ((Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C) :=
    h_step_hyp_45642.image _ continuous_subtype_val.continuousOn
  have hxim : x ∈ (Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C := ⟨⟨x, h_eq_hyp_1782⟩, hxC, rfl⟩
  exact h_step_hyp_14776 (h_step_hyp_44894 _ h_step_hyp_6472 hxim ⟨y', h_step_hyp_36306, rfl⟩)

theorem schemes_curves_prop_of_scheme_lem_496 {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsClopen (absSchemeSchemeDef f S) :=
  schemes_curves_prop_of_scheme_lem_172 (fun T hT => schemes_curves_prop_of_scheme_lem_118 p T hT) f S

theorem schemes_curves_prop_of_scheme_lem_692 {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsOpen (absSchemeSchemeDef f S) :=
  (schemes_curves_prop_of_scheme_lem_496 p f S).isOpen

private theorem schemes_curves_mem_of_bij_lem {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {f : R} (hf : f ∈ nonZeroDivisors R) :
    φ f ∈ nonZeroDivisors S := by
  have hfR : ∀ z : R, z * f = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hf).2
  have main : ∀ y : S, y * φ f = 0 → y = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : φ (z * f) = φ 0 := by
      rw [map_mul, hy, map_zero]
    have h1 : z * f = 0 := hφ.1 h0
    rw [hfR z h1, map_zero]
  have main' : ∀ y : S, φ f * y = 0 → y = 0 := by
    intro y hy
    refine main y ?_
    rw [mul_comm]
    exact hy
  exact mem_nonZeroDivisors_iff.mpr ⟨main', main⟩

private theorem scheme_eq_lem_300 {X : Scheme.{u}} (V A : X.Opens) (h_step_hyp_1986 : A ≤ V) :
    X.homOfLE h_step_hyp_1986 ''ᵁ (⊤ : A.toScheme.Opens) = Scheme.Opens.ι V ⁻¹ᵁ A := by
  have h_eq_hyp_5218 : X.homOfLE h_step_hyp_1986 ≫ Scheme.Opens.ι V = Scheme.Opens.ι A := by simp
  have matrix_linear_exists_lem_288 : ∀ w : A.toScheme, (Scheme.Opens.ι V).base ((X.homOfLE h_step_hyp_1986).base w)
      = (Scheme.Opens.ι A).base w := by
    intro w
    have h := congrArg (fun m : A.toScheme ⟶ X => ⇑m.base w) h_eq_hyp_5218
    exact h
  have hcomp : ⇑(Scheme.Opens.ι V).base ∘ ⇑(X.homOfLE h_step_hyp_1986).base
      = ⇑(Scheme.Opens.ι A).base := funext matrix_linear_exists_lem_288
  have hinj : Function.Injective ⇑(Scheme.Opens.ι V).base :=
    (Scheme.Opens.ι V).isEmbedding.injective
  refine le_antisymm ?_ ?_
  · rintro z ⟨w, -, rfl⟩
    have hmem : (Scheme.Opens.ι A).base w ∈ (A : Set X) := by
      rw [← Scheme.Opens.range_ι A]
      exact Set.mem_range_self w
    rw [← matrix_linear_exists_lem_288 w] at hmem
    exact hmem
  · intro z hz
    have hrange : ⇑(Scheme.Opens.ι V).base '' Set.range ⇑(X.homOfLE h_step_hyp_1986).base = (A : Set X) := by
      rw [← Set.range_comp, hcomp, Scheme.Opens.range_ι]
    have h_mem_hyp_1534 : (Scheme.Opens.ι V).base z ∈ (A : Set X) := hz
    rw [← hrange] at h_mem_hyp_1534
    obtain ⟨z', ⟨w, hw⟩, h_eq_hyp_7932⟩ := h_mem_hyp_1534
    refine ⟨w, trivial, ?_⟩
    refine hinj ?_
    exact (congrArg (⇑(Scheme.Opens.ι V).base) hw).trans h_eq_hyp_7932

private theorem scheme_prop_lem_36 {X : Scheme.{u}} (V A : X.Opens)
    (hA : IsAffineOpen A) (h_step_hyp_1986 : A ≤ V) :
    IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ A) := by
  have : IsAffine A.toScheme := hA
  have htop : IsAffineOpen (⊤ : A.toScheme.Opens) := by apply isAffineOpen_top
  have h1 : IsAffineOpen (X.homOfLE h_step_hyp_1986 ''ᵁ (⊤ : A.toScheme.Opens)) :=
    htop.image_of_isOpenImmersion (X.homOfLE h_step_hyp_1986)
  rwa [scheme_eq_lem_300 V A h_step_hyp_1986] at h1

private theorem ideal_scheme_eq_lem_72 {X : Scheme.{u}} (K : X.IdealSheafData) (V : X.Opens)
    (P : V.toScheme.affineOpens) (O : X.Opens) (hO : IsAffineOpen O)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ O) (h_scheme_hyp_26 : Scheme.Opens.ι V ''ᵁ P.1 = O) :
    (K.comap (Scheme.Opens.ι V)).ideal P =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) O P.1 e))
        (K.ideal ⟨O, hO⟩) := by
  subst h_scheme_hyp_26
  have : QuasiCompact (K.subschemeι ∣_ V) := inferInstance
  have h1 : K.ideal ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (Scheme.Opens.ι V ''ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι
        ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩, Scheme.IdealSheafData.ker_subschemeι]
  rw [scheme_dvd_of_ideal_lem K V,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ∣_ V) P,
    ideal_scheme_dvd_lem K.subschemeι V P e, h1]

private theorem scheme_prop_of_ideal_lem {X : Scheme.{u}} (K : X.IdealSheafData)
    (hK : SchemesCurvesNs714 K) (V : X.Opens) :
    SchemesCurvesNs714 (K.comap (Scheme.Opens.ι V)) := by
  intro x
  obtain ⟨Q, hxQ⟩ : ∃ Q : V.toScheme.affineOpens, x ∈ Q.1 := by
    have hx' : x ∈ (⊤ : V.toScheme.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top V.toScheme] at hx'
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp hx'
    exact ⟨Q, hQ⟩
  obtain ⟨U₁, f₁, h_step_hyp_15328, hf₁, h_step_hyp_14466⟩ := hK ((Scheme.Opens.ι V).base x)
  have h_scheme_mem_hyp : (Scheme.Opens.ι V).base x ∈ Scheme.Opens.ι V ''ᵁ Q.1 := ⟨x, hxQ, rfl⟩
  obtain ⟨s, h_step_hyp_20144, core_arithmetic_eq_lem_9086⟩ := U₁.2.exists_basicOpen_le
    (⟨(Scheme.Opens.ι V).base x, h_scheme_mem_hyp⟩ : ↥(Scheme.Opens.ι V ''ᵁ Q.1)) h_step_hyp_15328
  obtain ⟨f, hf, h_step_hyp_22060⟩ := ideal_mem_of_scheme_lem_2 K U₁ s f₁ hf₁ h_step_hyp_14466
  have h_step_hyp_1986 : X.basicOpen s ≤ V := le_trans h_step_hyp_20144 (Scheme.Opens.ι_image_le ..)
  have hP : IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) :=
    scheme_prop_lem_36 V (X.basicOpen s) (U₁.2.basicOpen s) h_step_hyp_1986
  have h_scheme_hyp_22 : Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) = X.basicOpen s :=
    scheme_eq_lem_354 V (X.basicOpen s) h_step_hyp_1986
  have hbij := AlgebraicGeometry.IsOpenImmersion.bij_scheme_prop_lem (Scheme.Opens.ι V)
    (X.basicOpen s) (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl h_scheme_hyp_22
  refine ⟨⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩,
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) (X.basicOpen s)
      (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl)) f, core_arithmetic_eq_lem_9086, ?_, ?_⟩
  · exact schemes_curves_mem_of_bij_lem _ hbij hf
  · rw [ideal_scheme_eq_lem_72 K V ⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩ (X.basicOpen s)
      (U₁.2.basicOpen s) le_rfl h_scheme_hyp_22, h_step_hyp_22060, Ideal.map_span, Set.image_singleton]

theorem schemes_curves_dvd_of_ideal_scheme_lem_8 {X X' : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : SchemesCurvesNs742 π Z) (U : X.Opens) :
    SchemesCurvesNs742 (π ∣_ U) (idealSchemeIdealDef_4 Z U) := by
  have hcomap : (idealSchemeIdealDef_4 Z U).comap (π ∣_ U)
      = (Z.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine And.intro ?_ ?_
  · rw [hcomap]
    exact scheme_prop_of_ideal_lem (Z.comap π) h.1 (π ⁻¹ᵁ U)
  · intro W g hg
    have hg' : SchemesCurvesNs714 (Z.comap (g ≫ Scheme.Opens.ι U)) := by
      rw [Scheme.IdealSheafData.comap_comp, ← schemes_curves_eq_of_ideal_scheme_lem_962]
      exact hg
    obtain ⟨t, ht, htu⟩ := h.2 W (g ≫ Scheme.Opens.ι U) hg'
    have ht' : t ≫ π = g ≫ Scheme.Opens.ι U := ht
    have hrange : Set.range ⇑t.base ⊆ Set.range ⇑(Scheme.Opens.ι (π ⁻¹ᵁ U)).base := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨w, rfl⟩
      have hr : (g ≫ Scheme.Opens.ι U).base w ∈ Set.range ⇑(Scheme.Opens.ι U).base :=
        Set.mem_range_self _
      rw [Scheme.Opens.range_ι, ← ht'] at hr
      simpa using hr
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange ≫ (π ∣_ U) = g
      rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, morphismRestrict_ι,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ht'
    · intro y hy
      have hy' : y ≫ (π ∣_ U) = g := hy
      have polynomial_rings_le_lem_1006 : y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U) = t := by
        refine htu _ ?_
        show (y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U)) ≫ π = g ≫ Scheme.Opens.ι U
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']
      show y = IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange
      rw [← cancel_mono (Scheme.Opens.ι (π ⁻¹ᵁ U)), polynomial_rings_le_lem_1006, IsOpenImmersion.lift_fac]

private theorem ideal_mem_of_bij_lem {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (hψ : Function.Bijective ψ) (t : S) (ht : t ∈ nonZeroDivisors S) :
    ∃ u : R, u ∈ nonZeroDivisors R ∧ Ideal.comap ψ (Ideal.span {t}) = Ideal.span {u} := by
  obtain ⟨u, hu⟩ := hψ.2 t
  obtain ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := mem_nonZeroDivisors_iff.mp ht
  refine ⟨u, ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro a ha
      have h' : t * ψ a = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := core_arithmetic_eq_lem_1284 (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
    · intro a ha
      have h' : ψ a * t = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := polynomial_rings_eq_lem_2624 (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
  · refine le_antisymm ?_ ?_
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', rfl⟩ := hψ.2 c
      rw [Ideal.mem_span_singleton]
      refine ⟨c', hψ.1 ?_⟩
      rw [map_mul, hu]
      exact hc
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hu]
      exact Ideal.mem_span_singleton_self t

private theorem schemes_curves_eq_of_scheme_lem_902 {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (x : A) :
    (inv φ).base (φ.base x) = x := by
  have h2 : (φ ≫ inv φ).base x = (𝟙 A : A ⟶ A).base x := by rw [IsIso.hom_inv_id]
  exact h2

private theorem schemes_curves_eq_of_scheme_lem_1114 {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (y : B) :
    φ.base ((inv φ).base y) = y := by
  have h2 : (inv φ ≫ φ).base y = (𝟙 B : B ⟶ B).base y := by rw [IsIso.inv_hom_id]
  exact h2

private theorem schemes_curves_prop_of_scheme_lem_372 {A Y : Scheme.{u}} (f : A ⟶ Y)
    [IsOpenImmersion f] (O : Y.Opens) (hO : IsAffineOpen O)
    (hle : O ≤ Scheme.Hom.opensRange f) : IsAffineOpen (f ⁻¹ᵁ O) := by
  have : IsOpenImmersion (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) := inferInstance
  have hr : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
      = Set.range ⇑(Scheme.Opens.ι O).base := by
    have h1 : Set.range ⇑(Scheme.Opens.ι O).base = (O : Set Y) := Scheme.Opens.range_ι O
    have h2 : ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
        = ⇑f.base ∘ ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := rfl
    rw [h1, h2, Set.range_comp, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (fun y hy => hle hy)
  have e := IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) (Scheme.Opens.ι O) hr
  have : IsAffine O.toScheme := hO
  have : IsOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) := inferInstance
  have h_step_hyp_6472 : (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) ''ᵁ (⊤ : O.toScheme.Opens) = f ⁻¹ᵁ O := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨y, -, rfl⟩
      have h3 : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base = ((f ⁻¹ᵁ O) : Set A) :=
        Scheme.Opens.range_ι (f ⁻¹ᵁ O)
      have h4 : (Scheme.Opens.ι (f ⁻¹ᵁ O)).base ((inv e.hom).base y)
          ∈ Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := ⟨(inv e.hom).base y, rfl⟩
      rw [h3] at h4
      exact h4
    · intro z hz
      refine ⟨e.hom.base (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)), trivial, ?_⟩
      exact congrArg (fun w : ↥(f ⁻¹ᵁ O) => (w : ↥A))
        (schemes_curves_eq_of_scheme_lem_902 e.hom (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)))
  have htop : IsAffineOpen (⊤ : O.toScheme.Opens) := isAffineOpen_top _
  have hres := htop.image_of_isOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O))
  rwa [h_step_hyp_6472] at hres

private theorem schemes_curves_eq_of_ideal_scheme_lem_616 {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] : K.comap φ = (K.subschemeι ≫ inv φ).ker := by
  have h_diff_on_diff_eventually_hyp : (K.subschemeι ≫ inv φ) ≫ φ = 𝟙 K.subscheme ≫ K.subschemeι := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hfst := Limits.pullback.lift_fst (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_diff_on_diff_eventually_hyp
  have hsnd := Limits.pullback.lift_snd (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_diff_on_diff_eventually_hyp
  have : IsIso (Limits.pullback.lift (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_diff_on_diff_eventually_hyp) := by
    refine ⟨⟨Limits.pullback.snd φ K.subschemeι, hsnd, ?_⟩⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst, ← Category.assoc, ← Limits.pullback.condition,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsnd, Category.comp_id, Category.id_comp]
  rw [schemes_curves_eq_of_ideal_scheme_lem_80 φ K, ← hfst, Scheme.Hom.ker_comp_of_isIso]

private theorem ideal_scheme_eq_lem_52 {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] (P : A.affineOpens) (Q : B.Opens) (h_step_hyp_42234 : IsAffineOpen Q)
    (h_mem_hyp_1032 : Q ≤ inv φ ⁻¹ᵁ P.1) (hQ : inv φ ⁻¹ᵁ P.1 = Q) :
    (K.comap φ).ideal P
      = Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) P.1 Q h_mem_hyp_1032))
          (K.ideal ⟨Q, h_step_hyp_42234⟩) := by
  subst hQ
  have : QuasiCompact (K.subschemeι ≫ inv φ) := inferInstance
  have happ : Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) h_mem_hyp_1032 = (inv φ).app P.1 :=
    (Scheme.Hom.app_eq_appLE (inv φ)).symm
  have hfac : ∀ a, (CommRingCat.Hom.hom ((K.subschemeι ≫ inv φ).app P.1)) a
      = (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1)))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) h_mem_hyp_1032)) a) := by
    intro a
    rw [happ]
    show (CommRingCat.Hom.hom ((inv φ).app P.1 ≫ K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have h_step_hyp_34258 : K.ideal ⟨inv φ ⁻¹ᵁ P.1, h_step_hyp_42234⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι ⟨inv φ ⁻¹ᵁ P.1, h_step_hyp_42234⟩,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [schemes_curves_eq_of_ideal_scheme_lem_616 K φ,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ≫ inv φ) P, h_step_hyp_34258]
  refine Ideal.ext fun a => ?_
  constructor
  · intro ha
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [← hfac a]
    exact RingHom.mem_ker.mp ha
  · intro ha
    refine RingHom.mem_ker.mpr ?_
    rw [hfac a]
    exact RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)

private theorem schemes_curves_prop_of_ideal_scheme_lem_260 {A B : Scheme.{u}} (K : B.IdealSheafData)
    (hK : SchemesCurvesNs714 K) (φ : A ⟶ B) [IsIso φ] :
    SchemesCurvesNs714 (K.comap φ) := by
  intro x
  obtain ⟨O, t, h_eq_hyp_5250, ht, h_step_hyp_29270⟩ := hK (φ.base x)
  have hsurj : O.1 ≤ Scheme.Hom.opensRange φ := by
    intro y _
    exact ⟨(inv φ).base y, schemes_curves_eq_of_scheme_lem_1114 φ y⟩
  have h_step_hyp_63032 : IsAffineOpen (φ ⁻¹ᵁ O.1) :=
    schemes_curves_prop_of_scheme_lem_372 φ O.1 O.2 hsurj
  have hpre : inv φ ⁻¹ᵁ (φ ⁻¹ᵁ O.1) = O.1 := by
    refine le_antisymm ?_ ?_
    · intro y hy
      have hy' : φ.base ((inv φ).base y) ∈ O.1 := hy
      rwa [schemes_curves_eq_of_scheme_lem_1114 φ y] at hy'
    · intro y hy
      show φ.base ((inv φ).base y) ∈ O.1
      rw [schemes_curves_eq_of_scheme_lem_1114 φ y]
      exact hy
  have h_step_hyp_6472 : inv φ ''ᵁ O.1 = φ ⁻¹ᵁ O.1 := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      show φ.base ((inv φ).base z) ∈ O.1
      rw [schemes_curves_eq_of_scheme_lem_1114 φ z]
      exact hz
    · intro y hy
      exact ⟨φ.base y, hy, schemes_curves_eq_of_scheme_lem_902 φ y⟩
  have : IsOpenImmersion (inv φ) := inferInstance
  have hbij := AlgebraicGeometry.IsOpenImmersion.bij_scheme_prop_lem (inv φ)
    (φ ⁻¹ᵁ O.1) O.1 hpre.ge h_step_hyp_6472
  obtain ⟨u, hu, h_mem_hyp_2074⟩ := ideal_mem_of_bij_lem
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) (φ ⁻¹ᵁ O.1) O.1 hpre.ge)) hbij t ht
  refine ⟨⟨φ ⁻¹ᵁ O.1, h_step_hyp_63032⟩, u, h_eq_hyp_5250, hu, ?_⟩
  rw [ideal_scheme_eq_lem_52 K φ ⟨φ ⁻¹ᵁ O.1, h_step_hyp_63032⟩ O.1 O.2 hpre.ge hpre, h_step_hyp_29270, h_mem_hyp_2074]

private theorem schemes_curves_prop_of_ideal_scheme_lem_366 {A Y : Scheme.{u}}
    (K : Y.IdealSheafData) (hK : SchemesCurvesNs714 K) (f : A ⟶ Y) [IsOpenImmersion f] :
    SchemesCurvesNs714 (K.comap f) := by
  have h1 : (K.comap (Scheme.Opens.ι f.opensRange)).comap f.isoOpensRange.hom = K.comap f := by
    rw [← Scheme.IdealSheafData.comap_comp, f.isoOpensRange_hom_ι]
  rw [← h1]
  exact schemes_curves_prop_of_ideal_scheme_lem_260 (K.comap (Scheme.Opens.ι f.opensRange))
    (scheme_prop_of_ideal_lem K hK f.opensRange) f.isoOpensRange.hom

theorem schemes_curves_prop_of_ideal_scheme_lem_390 {X X' V : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : SchemesCurvesNs742 π Z) (j : V ⟶ X) [IsOpenImmersion j] :
    SchemesCurvesNs742 (Limits.pullback.snd π j) (Z.comap j) := by
  obtain ⟨h_step_hyp_53988, huniv⟩ := h
  refine ⟨?_, ?_⟩
  · have hcomp : (Z.comap j).comap (Limits.pullback.snd π j)
        = (Z.comap π).comap (Limits.pullback.fst π j) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition]
    rw [hcomp]
    exact schemes_curves_prop_of_ideal_scheme_lem_366 (Z.comap π) h_step_hyp_53988
      (Limits.pullback.fst π j)
  · intro W g hg
    have hg' : SchemesCurvesNs714 (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨m, hm, h_step_hyp_51754⟩ := huniv W (g ≫ j) hg'
    refine ⟨Limits.pullback.lift m g hm, Limits.pullback.lift_snd m g hm, ?_⟩
    intro k hk
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Limits.pullback.lift_fst]
      refine h_step_hyp_51754 _ ?_
      show (k ≫ Limits.pullback.fst π j) ≫ π = g ≫ j
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hk]
    · rw [Limits.pullback.lift_snd]
      exact hk

end SchemesCurvesNs936

end
