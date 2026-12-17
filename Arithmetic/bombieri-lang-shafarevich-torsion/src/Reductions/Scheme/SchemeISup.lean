import Mathlib
import Reductions.Scheme.SchemeComapEq3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3964

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : AuxStruct71 X}

theorem aux_lem_4611 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    IsPullback (d.auxDef_2766 i) ((d.seq i).auxDef_109) s.auxDef_109 (d.cover.f i) := by
  have hsq : CommSq ((d.seq i).auxDef_109) (d.auxDef_2766 i) (d.cover.f i) s.auxDef_109 :=
    ⟨(d.aux_eq_lem_3019 i).symm⟩
  have h : IsPullback ((d.seq i).auxDef_109) (d.auxDef_2766 i) (d.cover.f i) s.auxDef_109 :=
    IsPullback.of_iso_pullback hsq (d.schemeDef_4 i) (d.aux_eq_lem_4189 i)
      (d.aux_eq_lem_15038 i).symm
  exact h.flip

private theorem aux_lem_23474 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    IsIso (pullback.snd (s.auxDef_109 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
  have hp := isPullback_morphismRestrict s.auxDef_109 f.smoothLocus
  have hc := isPullback_morphismRestrict (d.cover.f i) f.smoothLocus
  have ht := isPullback_morphismRestrict ((d.seq i).auxDef_109) (d.cover.f i ⁻¹ᵁ f.smoothLocus)
  have h_step_34892 := ht.paste_vert (d.aux_lem_4611 i).flip
  have hw : (((d.seq i).auxDef_109 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) ≫
        (d.cover.f i ∣_ f.smoothLocus)) ≫ f.smoothLocus.ι
      = ((((d.seq i).auxDef_109 ⁻¹ᵁ (d.cover.f i ⁻¹ᵁ f.smoothLocus)).ι) ≫ d.auxDef_2766 i)
        ≫ s.auxDef_109 := by
    rw [Category.assoc, hc.w]
    exact h_step_34892.w
  have hsq : IsPullback ((d.seq i).auxDef_109 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus))
      (hp.lift _ _ hw) (d.cover.f i ∣_ f.smoothLocus) (s.auxDef_109 ∣_ f.smoothLocus) := by
    refine IsPullback.of_bot ?_ ?_ hp
    · rw [hp.lift_snd, hc.w]
      exact h_step_34892
    · rw [hp.lift_fst]
  have hiso : IsIso ((d.seq i).auxDef_109 ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) := by
    rw [d.aux_eq_lem_4834 i]
    exact (d.fld_765 i).2.2.1
  have hcomp : IsIso (hsq.flip.isoPullback.hom ≫
      pullback.snd (s.auxDef_109 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
    rw [hsq.flip.isoPullback_hom_snd]
    exact hiso
  exact IsIso.of_isIso_comp_left hsq.flip.isoPullback.hom
    (pullback.snd (s.auxDef_109 ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus))

private theorem aux_eq_lem_8558 (d : AuxNs3964 k f s) :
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

private def schemeDef_47 (d : AuxNs3964 k f s) :
    Scheme.OpenCover.{u, u} (f.smoothLocus.toScheme) :=
  Scheme.Cover.mkOfCovers d.cover.I₀
    (fun i => (d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)
    (fun i => d.cover.f i ∣_ f.smoothLocus)
    (aux_eq_lem_8558 d)
    (fun i => show IsOpenImmersion (d.cover.f i ∣_ f.smoothLocus) from inferInstance)

theorem aux_lem_26984 (d : AuxNs3964 k f s) :
    IsIso (s.auxDef_109 ∣_ f.smoothLocus) := by
  have hh : ∀ i : d.cover.I₀, MorphismProperty.isomorphisms Scheme.{u}
      (Scheme.Cover.pullbackHom (schemeDef_47 d) (s.auxDef_109 ∣_ f.smoothLocus) i) := by
    intro i
    exact aux_lem_23474 d i
  have key : MorphismProperty.isomorphisms Scheme.{u} (s.auxDef_109 ∣_ f.smoothLocus) :=
    IsZariskiLocalAtTarget.of_openCover (schemeDef_47 d) hh
  exact key

end AuxNs3964

end AuxNs6572

end
