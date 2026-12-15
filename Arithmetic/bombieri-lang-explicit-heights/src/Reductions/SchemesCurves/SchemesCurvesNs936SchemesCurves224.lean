import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart30
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs564

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SchemesCurvesNs174 X}

theorem schemes_curves_prop_lem_224 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    IsPullback (d.schemesCurvesDef_186 i) ((d.seq i).schemesCurvesDef_12) s.schemesCurvesDef_12 (d.cover.f i) := by
  have hsq : CommSq ((d.seq i).schemesCurvesDef_12) (d.schemesCurvesDef_186 i) (d.cover.f i) s.schemesCurvesDef_12 :=
    ⟨(d.schemes_curves_eq_lem_678 i).symm⟩
  have h : IsPullback ((d.seq i).schemesCurvesDef_12) (d.schemesCurvesDef_186 i) (d.cover.f i) s.schemesCurvesDef_12 :=
    IsPullback.of_iso_pullback hsq (d.schemeDef i) (d.schemes_curves_eq_lem_996 i)
      (d.schemes_curves_eq_lem_3698 i).symm
  exact h.flip

private theorem schemes_curves_dvd_lem_14 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    IsIso (pullback.snd (s.schemesCurvesDef_12 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
  have hp := isPullback_morphismRestrict s.schemesCurvesDef_12 f.smoothLocus
  have hc := isPullback_morphismRestrict (d.cover.f i) f.smoothLocus
  have ht := isPullback_morphismRestrict ((d.seq i).schemesCurvesDef_12) (d.cover.f i ⁻¹ᵁ f.smoothLocus)
  have h_eq_hyp_6070 := ht.paste_vert (d.schemes_curves_prop_lem_224 i).flip
  have hw : (((d.seq i).schemesCurvesDef_12 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) ≫
        (d.cover.f i ∣_ f.smoothLocus)) ≫ f.smoothLocus.ι
      = ((((d.seq i).schemesCurvesDef_12 ⁻¹ᵁ (d.cover.f i ⁻¹ᵁ f.smoothLocus)).ι) ≫ d.schemesCurvesDef_186 i)
        ≫ s.schemesCurvesDef_12 := by
    rw [Category.assoc, hc.w]
    exact h_eq_hyp_6070.w
  have hsq : IsPullback ((d.seq i).schemesCurvesDef_12 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus))
      (hp.lift _ _ hw) (d.cover.f i ∣_ f.smoothLocus) (s.schemesCurvesDef_12 ∣_ f.smoothLocus) := by
    refine IsPullback.of_bot ?_ ?_ hp
    · rw [hp.lift_snd, hc.w]
      exact h_eq_hyp_6070
    · rw [hp.lift_fst]
  have hiso : IsIso ((d.seq i).schemesCurvesDef_12 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) := by
    rw [d.schemes_curves_eq_lem_1162 i]
    exact (d.prop_fld_546 i).2.2.1
  have hcomp : IsIso (hsq.flip.isoPullback.hom ≫
      pullback.snd (s.schemesCurvesDef_12 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
    rw [hsq.flip.isoPullback_hom_snd]
    exact hiso
  exact IsIso.of_isIso_comp_left hsq.flip.isoPullback.hom
    (pullback.snd (s.schemesCurvesDef_12 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus))

private theorem scheme_exists_lem_8 (d : SchemesCurvesNs564 k f s) :
    ∀ x : ↥(f.smoothLocus.toScheme), ∃ (i : d.cover.I₀)
      (y : ↥((d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)),
        (d.cover.f i ∣_ f.smoothLocus) y = x := by
  intro x
  have hsup : (⨆ i, (d.cover.f i).opensRange) = ⊤ := d.cover.iSup_opensRange
  have hx : (x.1 : ↥X) ∈ (⨆ i, (d.cover.f i).opensRange : X.Opens) := by
    rw [hsup]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hi' : (x.1 : ↥X) ∈ Set.range (d.cover.f i).base := hi
  obtain ⟨y₀, hy₀⟩ := hi'
  have hmem : y₀ ∈ (d.cover.f i ⁻¹ᵁ f.smoothLocus) := by
    show (d.cover.f i).base y₀ ∈ f.smoothLocus
    rw [hy₀]
    exact x.2
  refine ⟨i, ⟨y₀, hmem⟩, ?_⟩
  have h2 := congrFun (morphismRestrict_base (d.cover.f i) f.smoothLocus) ⟨y₀, hmem⟩
  refine h2.trans (Subtype.ext ?_)
  exact hy₀

private def schemeDef_42 (d : SchemesCurvesNs564 k f s) :
    Scheme.OpenCover.{u, u} (f.smoothLocus.toScheme) :=
  Scheme.Cover.mkOfCovers d.cover.I₀
    (fun i => (d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)
    (fun i => d.cover.f i ∣_ f.smoothLocus)
    (scheme_exists_lem_8 d)
    (fun i => show IsOpenImmersion (d.cover.f i ∣_ f.smoothLocus) from inferInstance)

theorem schemes_curves_dvd_lem_16 (d : SchemesCurvesNs564 k f s) :
    IsIso (s.schemesCurvesDef_12 ∣_ f.smoothLocus) := by
  have hh : ∀ i : d.cover.I₀, MorphismProperty.isomorphisms Scheme.{u}
      (Scheme.Cover.pullbackHom (schemeDef_42 d) (s.schemesCurvesDef_12 ∣_ f.smoothLocus) i) := by
    intro i
    exact schemes_curves_dvd_lem_14 d i
  have key : MorphismProperty.isomorphisms Scheme.{u} (s.schemesCurvesDef_12 ∣_ f.smoothLocus) :=
    IsZariskiLocalAtTarget.of_openCover (schemeDef_42 d) hh
  exact key

end SchemesCurvesNs564

end SchemesCurvesNs936

end
