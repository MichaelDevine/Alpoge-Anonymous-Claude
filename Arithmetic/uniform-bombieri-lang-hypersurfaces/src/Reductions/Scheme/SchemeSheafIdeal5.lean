import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal22
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafMvpolyEq9
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafRingHom9
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem scheme_comap_of_sheaf_lem_2 {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : AuxNs4589 k p A m H) :
    AuxNs4589 K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, h_step_49023⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have h_step_24819 : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_step_24819, hxU, ?_⟩
  rcases h_step_49023 with ⟨hdisj, h_step_49384⟩ | ⟨n, c, j, hH, aux_sym_2239⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [scheme_comap_of_sheaf_lem_18 p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := comap_of_sheaf_lem_11 (pullback.fst p (Spec.map φ)) H U
      rw [h_step_49384, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.schemeDef_194 (scheme_lem_60 p φ), j, ?_, ?_⟩
    · refine eq_of_scheme_sheaf_lem_72 h_step_24819
        (c.schemeDef_194 (scheme_lem_60 p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_step_24819⟩ le_rfl,
        c.ideal_eq_of_sheaf_finset_lem hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [AuxNs4495.eq_of_scheme_lem_446]
    · refine (iff_of_sheaf_lem_14 K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m h_step_24819
        (c.schemeDef_194 (scheme_lem_60 p φ)) j).mpr ?_
      rw [scheme_comap_of_sheaf_lem_23 p φ m A,
        Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (sheafDef_2 k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_step_24819⟩ le_rfl,
        AuxNs4495.eq_of_scheme_lem_446]
      exact Ideal.mem_map_of_mem _ ((iff_of_sheaf_lem_14 k p A m hU c j).mp aux_sym_2239)

namespace AuxNs6228

private theorem comap_of_scheme_sheaf_lem_53 (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (schemeRingHomDef_25 k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : AuxNs4589 k p A m H) :
    AuxNs4589 L (pullback.snd p (schemeRingHomDef_25 k L f))
      (A.comap (pullback.fst p (schemeRingHomDef_25 k L f))) m
      (H.comap (pullback.fst p (schemeRingHomDef_25 k L f))) := by
  revert hft
  rw [scheme_eq_of_ring_hom_lem_10 k L f]
  intro hft
  exact @scheme_comap_of_sheaf_lem_2 k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem comap_of_scheme_sheaf_lem_59 (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (h_step_52795 : AuxNs918 p [H]) :
    AuxNs918 (pullback.snd p (schemeRingHomDef_25 k L f))
      [H.comap (pullback.fst p (schemeRingHomDef_25 k L f))] := by
  rw [scheme_eq_of_ring_hom_lem_10 k L f]
  exact scheme_comap_of_sheaf_lem_5 p (CommRingCat.ofHom f) [H] h_step_52795

theorem aux_lem_31588 : sheafRingHomComapDef.{u} := by
  intro S L instL h_step_34041 f hV hV' H hadm h_step_52795
  refine ⟨?_, ?_⟩
  · rw [S.eq_of_ring_hom_lem_313 L f, S.comap_of_ring_hom_lem L f, S.eq_of_ring_hom_lem_217 L f]
    intro h_step_54781
    exact @comap_of_scheme_sheaf_lem_53 S.base L S.instField instL hV.charZero
      h_step_34041 S.scheme S.aux_sym_535 hV.smooth hV.fld_2769 f h_step_54781 S.ideal S.mult H
      (@hadm hV.fld_2769)
  · rw [S.eq_of_ring_hom_lem_313 L f]
    exact @comap_of_scheme_sheaf_lem_59 S.base L S.instField instL S.scheme S.aux_sym_535
      hV.smooth f H h_step_52795

end AuxNs6228

end AuxNs6572

end
