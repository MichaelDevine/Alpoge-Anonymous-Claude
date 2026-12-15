import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart29
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs372

abbrev IsIdealSchemeSchemeLePred {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) : X.Opens :=
  (Opens.map e.hom.base).obj U

private theorem scheme_le_of_ideal_lem {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker I.subschemeι
      ≤ Scheme.Hom.ker ((I.comap f.hom).subschemeι ≫ f.hom) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.IdealSheafData.le_map_comap I f.hom

private theorem scheme_le_of_ideal_lem_4 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker (I.comap f.hom).subschemeι
      ≤ Scheme.Hom.ker (I.subschemeι ≫ f.inv) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  have h : (I.comap f.hom).comap f.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 := Scheme.IdealSheafData.le_map_comap (I.comap f.hom) f.inv
  rw [h] at h2
  exact h2

private theorem schemes_curves_eq_of_ideal_scheme_lem_10 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    ∃ g : (I.comap f.hom).subscheme ≅ I.subscheme,
      g.hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by
  have hc := IsClosedImmersion.lift_fac I.subschemeι
    ((I.comap f.hom).subschemeι ≫ f.hom) (scheme_le_of_ideal_lem f I)
  have hd := IsClosedImmersion.lift_fac (I.comap f.hom).subschemeι
    (I.subschemeι ≫ f.inv) (scheme_le_of_ideal_lem_4 f I)
  set c := IsClosedImmersion.lift I.subschemeι ((I.comap f.hom).subschemeι ≫ f.hom)
    (scheme_le_of_ideal_lem f I)
  set d := IsClosedImmersion.lift (I.comap f.hom).subschemeι (I.subschemeι ≫ f.inv)
    (scheme_le_of_ideal_lem_4 f I)
  refine ⟨⟨c, d, ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (I.comap f.hom).subschemeι, Category.assoc, hd, ← Category.assoc, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hc, ← Category.assoc, hd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

def idealSchemeDef_40 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap f.hom).subscheme ≅ I.subscheme :=
  (schemes_curves_eq_of_ideal_scheme_lem_10 f I).choose

@[reassoc]
theorem schemes_curves_eq_of_ideal_scheme_lem_34 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (idealSchemeDef_40 f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom :=
  (schemes_curves_eq_of_ideal_scheme_lem_10 f I).choose_spec

@[reassoc]
theorem schemes_curves_eq_of_scheme_lem_186 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (IsIdealSchemeSchemeLePred e U).ι ≫ e.hom = (schemeSchemeDef_62 e U).hom ≫ U.ι := by
  rw [schemes_curves_eq_of_scheme_lem_752, Scheme.Hom.resLE_comp_ι]

@[reassoc]
theorem schemes_curves_eq_of_ideal_scheme_lem_650 {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (schemeSchemeDef_62 e U).hom).subschemeι ≫ (IsIdealSchemeSchemeLePred e U).ι ≫ e.hom
      = (idealSchemeDef_40 (schemeSchemeDef_62 e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [schemes_curves_eq_of_scheme_lem_186, ← Category.assoc, ← schemes_curves_eq_of_ideal_scheme_lem_34, Category.assoc]

private theorem supp_eq_of_ideal_scheme_lem_12 {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := schemes_curves_eq_of_ideal_scheme_lem_108 g J 1
  rw [ideal_supp_abs_le_lem, ideal_supp_abs_le_lem] at h
  exact h

private theorem supp_subset_of_ideal_lem_4 {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [supp_eq_of_ideal_scheme_lem_12, supp_eq_of_ideal_scheme_lem_12]
  exact Set.preimage_mono h

private theorem schemes_curves_eq_of_scheme_lem_570 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp

private theorem schemes_curves_mem_lem_202 {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {T : Set α} (hT : T ∈ irreducibleComponents α) :
    ⇑h '' T ∈ irreducibleComponents β := by
  have h_step_hyp_6472 : IsIrreducible (⇑h '' T) := hT.1.image _ h.continuous.continuousOn
  refine ⟨h_step_hyp_6472, ?_⟩
  intro S hS hsub
  have h2 : ⇑h.symm '' S = ⇑h ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨h y, hy, by simp⟩
  have hpre : IsIrreducible (⇑h ⁻¹' S) := by
    rw [← h2]
    exact hS.image _ h.symm.continuous.continuousOn
  have h_ideal_mem_hyp_60 : T ⊆ ⇑h ⁻¹' S := fun y hy => hsub ⟨y, hy, rfl⟩
  have h3 : ⇑h ⁻¹' S ⊆ T := hT.2 hpre h_ideal_mem_hyp_60
  intro y hy
  refine ⟨h.symm y, h3 ?_, by simp⟩
  simpa using hy

private theorem schemes_curves_eq_of_ideal_scheme_lem_916 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (IsIdealSchemeSchemeLePred e V).ι = (A.comap V.ι).comap (schemeSchemeDef_62 e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_scheme_lem_186]

private theorem schemes_curves_eq_of_ideal_scheme_lem_770 {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (idealSchemeDef_40 r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    schemes_curves_eq_of_ideal_scheme_lem_34]

private theorem supp_scheme_subset_of_ideal_lem_2 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (IsIdealSchemeSchemeLePred e V).ι).support :
        Set ↥(IsIdealSchemeSchemeLePred e V).toScheme)
      ⊆ ((B.comap (schemeSchemeDef_62 e V).hom).support : Set ↥(IsIdealSchemeSchemeLePred e V).toScheme) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_916]
  exact supp_subset_of_ideal_lem_4 (schemeSchemeDef_62 e V) h

private theorem supp_scheme_prop_of_ideal_lem {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (schemeSchemeDef_62 e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (IsIdealSchemeSchemeLePred e V).ι).support :
        Set ↥(IsIdealSchemeSchemeLePred e V).toScheme)) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_916, supp_eq_of_ideal_scheme_lem_12 (schemeSchemeDef_62 e V) (A.comap V.ι), ← schemes_curves_eq_of_scheme_lem_570,
    ← schemes_curves_eq_of_ideal_scheme_lem_34, schemes_curves_eq_of_scheme_lem_570]
  exact h.preimage (idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom.continuous

private theorem schemes_curves_eq_of_ideal_scheme_lem_840 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (schemeSchemeDef_62 e V).hom).subschemeι ≫ (IsIdealSchemeSchemeLePred e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← schemes_curves_eq_of_scheme_lem_570, ← schemes_curves_eq_of_scheme_lem_570, Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_650]

private theorem schemes_curves_eq_of_ideal_scheme_lem_584 {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h

private theorem schemes_curves_exists_of_ideal_scheme_lem {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_420 {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (CoreArithmeticNs598 : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        CoreArithmeticNs598.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (schemeSchemeDef_62 e V).hom).subscheme)
    (hx : ((B.comap (schemeSchemeDef_62 e V).hom).subschemeι ≫ (IsIdealSchemeSchemeLePred e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (schemeSchemeDef_62 e V).hom).subscheme.Opens, x ∈ O ∧
      (CoreArithmeticNs598.comap (idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (IsIdealSchemeSchemeLePred e V).ι).comap
          (B.comap (schemeSchemeDef_62 e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have h_mem_hyp_668 : x ∈ ⇑(idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← schemes_curves_eq_of_ideal_scheme_lem_840 e V B Mem] at h_mem_hyp_668
    exact h_mem_hyp_668
  obtain ⟨O, h_eq_hyp_5250, hO⟩ := h ((idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom.base x) hx'
  refine ⟨IsIdealSchemeSchemeLePred (idealSchemeDef_40 (schemeSchemeDef_62 e V) B) O, h_eq_hyp_5250, ?_⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_916, schemes_curves_eq_of_ideal_scheme_lem_916, schemes_curves_eq_of_ideal_scheme_lem_770, schemes_curves_eq_of_ideal_scheme_lem_916, hO]

private theorem schemes_curves_prop_of_ideal_scheme_lem_76 {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (CoreArithmeticNs598 : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      SchemesCurvesNs542 T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (CoreArithmeticNs598.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    SchemesCurvesNs542 (B.comap (schemeSchemeDef_62 e V).hom).subscheme
      ((B.comap (schemeSchemeDef_62 e V).hom).subschemeι ≫ (IsIdealSchemeSchemeLePred e V).ι ≫ e.hom ≫ p)
      (CoreArithmeticNs598.comap (idealSchemeDef_40 (schemeSchemeDef_62 e V) B).hom) μ
      (⇑((B.comap (schemeSchemeDef_62 e V).hom).subschemeι ≫ (IsIdealSchemeSchemeLePred e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (IsIdealSchemeSchemeLePred e V).ι).comap
        (B.comap (schemeSchemeDef_62 e V).hom).subschemeι) := by
  have ht := h (B.comap (schemeSchemeDef_62 e V).hom).subscheme (idealSchemeDef_40 (schemeSchemeDef_62 e V) B)
  rw [← schemes_curves_eq_of_ideal_scheme_lem_650_assoc, ← schemes_curves_eq_of_ideal_scheme_lem_840, ← schemes_curves_eq_of_ideal_scheme_lem_770,
    ← schemes_curves_eq_of_ideal_scheme_lem_916] at ht
  exact ht

theorem schemes_curves_prop_of_ideal_scheme_lem_352 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : IsIdealSchemePropPred2 q D) : IsIdealSchemePropPred2 (e.hom ≫ q) (D.comap e.hom) := by
  rw [schemes_curves_iff_of_ideal_scheme_lem_28] at h ⊢
  exact ⟨h.1.schemes_curves_prop_of_ideal_scheme_lem_388 e, schemes_curves_prop_of_ideal_scheme_lem_106 q e D h.2⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_532 {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) (h : IsIdealSchemePropPred2 (U.ι ≫ p) H) :
    IsIdealSchemePropPred2 ((IsIdealSchemeSchemeLePred e U).ι ≫ e.hom ≫ p) (H.comap (schemeSchemeDef_62 e U).hom) := by
  have h' := schemes_curves_prop_of_ideal_scheme_lem_352 (U.ι ≫ p) (schemeSchemeDef_62 e U) H h
  rwa [← Category.assoc, ← schemes_curves_eq_of_scheme_lem_186, Category.assoc] at h'

theorem schemes_curves_prop_of_ideal_scheme_lem_560 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : SchemesCurvesNs420 I) : SchemesCurvesNs420 (I.comap f.hom) := by
  rw [supp_iff_of_ideal_scheme_lem] at h ⊢
  intro T hT hsub
  refine h (⇑f.hom.base '' T) ?_ ?_
  · exact schemes_curves_mem_lem_202 (Scheme.homeoOfIso f) hT
  · rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ ((I.comap f.hom).support : Set ↥X) := hsub hx
    rw [supp_eq_of_ideal_scheme_lem_12 f I] at hx'
    exact hx'

end SchemesCurvesNs372

theorem supp_mem_lem_6 : IdealSuppSchemeStruct6.{u} := by
  intro k inst W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 h_step_hyp_25228 h_step_hyp_5062 W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [SchemesCurvesNs372.supp_eq_of_ideal_scheme_lem_12 e Z] at h1
    exact h1
  refine SchemesCurvesNs130.core_arithmetic_prop_lem_28
    (fun z' hz' => SchemesCurvesNs372.IsIdealSchemeSchemeLePred e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (schemeSchemeDef_62 e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_532 p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => SchemesCurvesNs372.supp_scheme_subset_of_ideal_lem_2 e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (h_abs_hyp_8 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => SchemesCurvesNs372.supp_scheme_subset_of_ideal_lem_2 e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (h_step_hyp_13196 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun CoreArithmeticNs598 => CoreArithmeticNs598.comap (SchemesCurvesNs372.idealSchemeDef_40
        (schemeSchemeDef_62 e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine SchemesCurvesNs372.supp_scheme_prop_of_ideal_lem e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (h_step_hyp_62206 (e.hom.base z') (hsupp z' hz') ?_)
    exact SchemesCurvesNs372.schemes_curves_eq_of_ideal_scheme_lem_584 _ hnone
  · intro z' hz' h_step_hyp_18774 heq
    obtain ⟨CoreArithmeticNs598, h_card_hyp_38, rfl⟩ := SchemesCurvesNs372.schemes_curves_exists_of_ideal_scheme_lem _ heq
    exact SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_560 _ CoreArithmeticNs598
      (h_step_hyp_60320 (e.hom.base z') (hsupp z' hz') CoreArithmeticNs598 h_card_hyp_38)
  · intro z' hz' h_step_hyp_18774 heq x hx
    obtain ⟨CoreArithmeticNs598, h_card_hyp_38, rfl⟩ := SchemesCurvesNs372.schemes_curves_exists_of_ideal_scheme_lem _ heq
    exact SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_420 e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) CoreArithmeticNs598
      (h_step_hyp_13894 (e.hom.base z') (hsupp z' hz') CoreArithmeticNs598 h_card_hyp_38) x hx
  · intro z' hz' h_step_hyp_18774 heq
    obtain ⟨CoreArithmeticNs598, h_card_hyp_38, rfl⟩ := SchemesCurvesNs372.schemes_curves_exists_of_ideal_scheme_lem _ heq
    exact SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_76 p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) CoreArithmeticNs598
      (h_step_hyp_5062 (e.hom.base z') (hsupp z' hz') CoreArithmeticNs598 h_card_hyp_38)

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_316 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_388 supp_mem_lem_6 e h

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_316 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_388 supp_mem_lem_6 e h

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_200 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_380 supp_mem_lem_6 e hp h

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_200 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs130 W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_380 supp_mem_lem_6 e hp h

end SchemesCurvesNs936

end
