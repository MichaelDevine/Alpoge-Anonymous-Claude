import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

universe u

noncomputable abbrev schemeSchemeDef_48 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) : Scheme.{u} :=
  ∐ fun i => (U i).toScheme

noncomputable abbrev schemeDef_148 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    schemeSchemeDef_48 Y U ⟶ Y :=
  Sigma.desc fun i => (U i).ι

theorem scheme_eq_lem_96 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ schemeDef_148 Y U = (U i).ι := by
  simp

theorem scheme_eq_lem_342 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι)
    {Z : Scheme.{u}} (h : Y ⟶ Z) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ schemeDef_148 Y U ≫ h = (U i).ι ≫ h := by
  simp

theorem schemes_curves_prop_of_scheme_lem_262 (Y : Scheme.{u}) {ι : Type u} [Finite ι] (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) : IsAffine (schemeSchemeDef_48 Y U) := by
  have : ∀ i, IsAffine (U i).toScheme := fun i => hU i
  exact inferInstanceAs (IsAffine (∐ fun i => (U i).toScheme))

private theorem schemes_curves_prop_lem_1618
    {A B : Type u} [CommRing A] [CommRing B] [_root_.IsReduced B] (e : A ≃+* B) :
    _root_.IsReduced A :=
  ⟨fun _ hx => e.injective (((hx.map e).eq_zero).trans (map_zero e).symm)⟩

private theorem schemes_curves_prop_of_scheme_lem_680 (X : Scheme.{u})
    (h : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)) : IsReduced X := by
  have := h
  exact isReduced_of_isReduced_stalk X

theorem schemes_curves_prop_of_scheme_lem_308 (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (schemeSchemeDef_48 Y U) := by
  refine schemes_curves_prop_of_scheme_lem_680 _ ?_
  intro x
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun i => (U i).toScheme).surjective x
  have hx' : (Sigma.ι (fun i => (U i).toScheme) i).base y = x := by simpa using hx
  subst hx'
  exact schemes_curves_prop_lem_1618
    (((asIso ((Sigma.ι (fun i => (U i).toScheme) i).stalkMap y)).commRingCatIsoToRingEquiv).trans
      ((asIso (((U i).ι).stalkMap y)).commRingCatIsoToRingEquiv.symm))

instance h_step_hyp_44038 (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (schemeSchemeDef_48 Y U) :=
  schemes_curves_prop_of_scheme_lem_308 Y U

theorem schemes_curves_eq_lem_3886 : IsZariskiLocalAtSource (@Etale.{u}) := by
  have h_mvpoly_poly_hyp_12 : HasRingHomProperty (@Etale.{u}) RingHom.Etale := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Etale.{u}) _ h_mvpoly_poly_hyp_12

theorem schemes_curves_prop_of_scheme_lem_392 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Etale (f i)) : Etale (Sigma.desc f) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := schemes_curves_eq_lem_3886
  exact IsZariskiLocalAtSource.sigmaDesc hf

theorem schemes_curves_prop_of_scheme_lem_66 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (schemeDef_148 Y U) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := schemes_curves_eq_lem_3886
  exact IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance

instance h_step_hyp_62228 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (schemeDef_148 Y U) :=
  schemes_curves_prop_of_scheme_lem_66 Y U

theorem SchemeStruct24 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (schemeDef_148 Y U) := by
  have : Etale (schemeDef_148 Y U) := schemes_curves_prop_of_scheme_lem_66 Y U
  infer_instance

instance h_step_hyp_23932 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (schemeDef_148 Y U) :=
  SchemeStruct24 Y U

theorem surj_prop_of_scheme_lem_18 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (hU : iSup U = ⊤) : Surjective (schemeDef_148 Y U) := by
  constructor
  intro y
  have hy : y ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨(Sigma.ι (fun i => (U i).toScheme) i).base (⟨y, hi⟩ : ↥((U i).toScheme)), ?_⟩
  exact congrArg (fun f : (U i).toScheme ⟶ Y => f.base (⟨y, hi⟩ : ↥((U i).toScheme)))
    (scheme_eq_lem_96 Y U i)

private theorem schemes_curves_mem_of_scheme_lem_38 (Y : Scheme.{u}) (x : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U := by
  refine ⟨(Y.affineOpenCover.3 (Y.affineOpenCover.4 x)).opensRange,
    isAffineOpen_opensRange _, ?_⟩
  exact Y.affineOpenCover.5 x

theorem SchemeStruct (Y : Scheme.{u}) [CompactSpace Y] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Y.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ := by
  classical
  choose V hV hxV using schemes_curves_mem_of_scheme_lem_38 Y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Y => (V x : Set Y))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨{ x : Y // x ∈ t }, inferInstance, fun i => V i.1, fun i => hV i.1, ?_⟩
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

private theorem schemes_curves_prop_lem_72 (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem surj_scheme_exists_lem_2 {k : Type u} [Field k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsReduced Y] :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (g : W ⟶ Y),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
        Etale g ∧ Surjective g ∧ g ≫ p = q := by
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := schemes_curves_prop_lem_72 k
  have hcs : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_exp_le_hyp_126 : CompactSpace ↥Y := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  obtain ⟨ι, hι, U, h_step_hyp_37136, h_step_hyp_42104⟩ := SchemeStruct Y
  have : Finite ι := hι
  have hW : IsAffine (schemeSchemeDef_48 Y U) := schemes_curves_prop_of_scheme_lem_262 Y U h_step_hyp_37136
  have : CompactSpace ↥(schemeSchemeDef_48 Y U) := inferInstance
  refine ⟨schemeSchemeDef_48 Y U, schemeDef_148 Y U ≫ p, schemeDef_148 Y U, hW,
    schemes_curves_prop_of_scheme_lem_308 Y U, ?_, ?_, schemes_curves_prop_of_scheme_lem_66 Y U,
    surj_prop_of_scheme_lem_18 Y U h_step_hyp_42104, rfl⟩
  · infer_instance
  · exact schemes_curves_prop_of_scheme_lem_338 _

theorem schemes_curves_eq_lem_3362 : IsZariskiLocalAtSource (@Smooth.{u}) := by
  have h_mvpoly_poly_hyp_12 : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{u}) _ h_mvpoly_poly_hyp_12

instance h_step_hyp_59816 : IsZariskiLocalAtSource (@Smooth.{u}) :=
  schemes_curves_eq_lem_3362

theorem schemes_curves_prop_of_scheme_lem_30 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Smooth (f i)) : Smooth (Sigma.desc f) :=
  IsZariskiLocalAtSource.sigmaDesc hf

end SchemesCurvesNs936
