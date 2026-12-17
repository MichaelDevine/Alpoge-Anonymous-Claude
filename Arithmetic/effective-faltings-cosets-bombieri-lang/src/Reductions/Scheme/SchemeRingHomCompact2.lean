import Mathlib
import Reductions.Scheme.SchemeSheafCompact

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AuxNs6572

universe u

noncomputable abbrev schemeDef_241 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) : Scheme.{u} :=
  ∐ fun i => (U i).toScheme

noncomputable abbrev schemeDef_161 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    schemeDef_241 Y U ⟶ Y :=
  Sigma.desc fun i => (U i).ι

theorem eq_of_scheme_lem_139 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ schemeDef_161 Y U = (U i).ι := by
  simp

theorem eq_of_scheme_lem_519 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι)
    {Z : Scheme.{u}} (h : Y ⟶ Z) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ schemeDef_161 Y U ≫ h = (U i).ι ≫ h := by
  simp

theorem of_scheme_lem_150 (Y : Scheme.{u}) {ι : Type u} [Finite ι] (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) : IsAffine (schemeDef_241 Y U) := by
  have : ∀ i, IsAffine (U i).toScheme := fun i => hU i
  exact inferInstanceAs (IsAffine (∐ fun i => (U i).toScheme))

private theorem of_ring_hom_lem_215
    {A B : Type u} [CommRing A] [CommRing B] [_root_.IsReduced B] (e : A ≃+* B) :
    _root_.IsReduced A :=
  ⟨fun _ hx => e.injective (((hx.map e).eq_zero).trans (map_zero e).symm)⟩

private theorem of_scheme_lem_409 (X : Scheme.{u})
    (h : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)) : IsReduced X := by
  have := h
  exact isReduced_of_isReduced_stalk X

theorem of_scheme_lem_180 (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (schemeDef_241 Y U) := by
  refine of_scheme_lem_409 _ ?_
  intro x
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun i => (U i).toScheme).surjective x
  have hx' : (Sigma.ι (fun i => (U i).toScheme) i).base y = x := by simpa using hx
  subst hx'
  exact of_ring_hom_lem_215
    (((asIso ((Sigma.ι (fun i => (U i).toScheme) i).stalkMap y)).commRingCatIsoToRingEquiv).trans
      ((asIso (((U i).ι).stalkMap y)).commRingCatIsoToRingEquiv.symm))

instance h_step_38909 (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (schemeDef_241 Y U) :=
  of_scheme_lem_180 Y U

theorem aux_lem_31823 : IsZariskiLocalAtSource (@Etale.{u}) := by
  have h_step_3492 : HasRingHomProperty (@Etale.{u}) RingHom.Etale := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Etale.{u}) _ h_step_3492

theorem of_scheme_lem_235 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Etale (f i)) : Etale (Sigma.desc f) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := aux_lem_31823
  exact IsZariskiLocalAtSource.sigmaDesc hf

theorem of_scheme_lem_40 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (schemeDef_161 Y U) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := aux_lem_31823
  exact IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance

instance h_step_55093 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (schemeDef_161 Y U) :=
  of_scheme_lem_40 Y U

theorem of_scheme_lem_121 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (schemeDef_161 Y U) := by
  have : Etale (schemeDef_161 Y U) := of_scheme_lem_40 Y U
  infer_instance

instance h_step_21205 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (schemeDef_161 Y U) :=
  of_scheme_lem_121 Y U

theorem surjective_of_scheme_i_sup_lem_2 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (hU : iSup U = ⊤) : Surjective (schemeDef_161 Y U) := by
  constructor
  intro y
  have hy : y ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨(Sigma.ι (fun i => (U i).toScheme) i).base (⟨y, hi⟩ : ↥((U i).toScheme)), ?_⟩
  exact congrArg (fun f : (U i).toScheme ⟶ Y => f.base (⟨y, hi⟩ : ↥((U i).toScheme)))
    (eq_of_scheme_lem_139 Y U i)

private theorem mem_of_scheme_lem_32 (Y : Scheme.{u}) (x : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U := by
  refine ⟨(Y.affineOpenCover.3 (Y.affineOpenCover.4 x)).opensRange,
    isAffineOpen_opensRange _, ?_⟩
  exact Y.affineOpenCover.5 x

theorem i_sup_eq_of_scheme_compact_lem (Y : Scheme.{u}) [CompactSpace Y] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Y.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ := by
  classical
  choose V hV hxV using mem_of_scheme_lem_32 Y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Y => (V x : Set Y))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨{ x : Y // x ∈ t }, inferInstance, fun i => V i.1, fun i => hV i.1, ?_⟩
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

private theorem scheme_subsingleton_lem (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem scheme_eq_lem_60 {k : Type u} [Field k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsReduced Y] :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (g : W ⟶ Y),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
        Etale g ∧ Surjective g ∧ g ≫ p = q := by
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := scheme_subsingleton_lem k
  have hcs : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_44954 : CompactSpace ↥Y := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  obtain ⟨ι, hι, U, h_step_32797, h_step_37136⟩ := i_sup_eq_of_scheme_compact_lem Y
  have : Finite ι := hι
  have hW : IsAffine (schemeDef_241 Y U) := of_scheme_lem_150 Y U h_step_32797
  have : CompactSpace ↥(schemeDef_241 Y U) := inferInstance
  refine ⟨schemeDef_241 Y U, schemeDef_161 Y U ≫ p, schemeDef_161 Y U, hW,
    of_scheme_lem_180 Y U, ?_, ?_, of_scheme_lem_40 Y U,
    surjective_of_scheme_i_sup_lem_2 Y U h_step_37136, rfl⟩
  · infer_instance
  · exact of_scheme_compact_lem _

theorem aux_lem_27785 : IsZariskiLocalAtSource (@Smooth.{u}) := by
  have h_step_3492 : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{u}) _ h_step_3492

instance h_step_52921 : IsZariskiLocalAtSource (@Smooth.{u}) :=
  aux_lem_27785

theorem of_scheme_lem_17 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Smooth (f i)) : Smooth (Sigma.desc f) :=
  IsZariskiLocalAtSource.sigmaDesc hf

end AuxNs6572
