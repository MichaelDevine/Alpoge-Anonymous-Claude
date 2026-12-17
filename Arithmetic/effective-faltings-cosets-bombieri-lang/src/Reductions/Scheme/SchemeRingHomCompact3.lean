import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafFinsetEq3
import Reductions.Scheme.SchemeMod6
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheafLocalRing
import Reductions.Scheme.SchemeDefs
import Reductions.Scheme.SchemeDefs2
import Reductions.Scheme.SchemeSheafRingHom19
import Reductions.Scheme.SchemeMod2
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListDefs7

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem aux_lem_3704 :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have h_step_3492 : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ h_step_3492

private theorem aux_lem_13549 :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have h_step_3492 : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ h_step_3492

private theorem of_scheme_lem_168 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := aux_lem_3704
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem of_scheme_lem_100 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := aux_lem_13549
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem scheme_eq_of_i_sup_lem (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_step_52795 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → AuxNs918 q [])
    (Y V : Scheme.{u}) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_1632] [AlgebraicGeometry.QuasiCompact aux_sym_1632]
    (G : AuxNs5119 k Y aux_sym_9633) (P : AuxNs3935 G)
    (H : AuxNs5119 k V aux_sym_1632) (Q : AuxNs3935 H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ aux_sym_9633 = aux_sym_1632)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, SchemeStruct4 P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).auxDef_10777) = ⊤) :
    ∃ (V'' : Scheme.{u}) (h_step_19306 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_step_19306 ∧ AlgebraicGeometry.QuasiCompact h_step_19306 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ aux_sym_1632 = h_step_19306 ∧
      (∃ (G' : AuxNs5119 k V'' h_step_19306) (f : G'.aux_sym_2645 ⟶ G.aux_sym_2645),
        Nonempty (AuxNs3935 G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.aux_sym_4708 = G'.aux_sym_4708 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : AuxNs5119 k V'' h_step_19306) (g : H'.aux_sym_2645 ⟶ H.aux_sym_2645),
        Nonempty (AuxNs3935 H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.aux_sym_4708 = H'.aux_sym_4708 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_step_22337 : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_34966 : ∀ i, IsAffine (((ch i).auxDef_10777).toScheme) := fun i =>
    (ch i).aux_lem_11192
  have h_step_41018 : ∀ i, IsAffine ((ch i).aux_sym_2645) := fun i => (ch i).fld_1579
  have h_step_51200 : ∀ i, IsAffine ((H.aux_sym_2645.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.aux_sym_2645).basicOpen ((ch i).func)
  have h_step_24819 : IsAffine (schemeDef_241 V fun i => (ch i).auxDef_10777) :=
    of_scheme_lem_150 V _ fun i => (ch i).aux_lem_11192
  have h_step_45957 : CompactSpace ↥(schemeDef_241 V fun i => (ch i).auxDef_10777) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨schemeDef_241 V (fun i => (ch i).auxDef_10777),
    (schemeDef_161 V fun i => (ch i).auxDef_10777) ≫ aux_sym_1632,
    schemeDef_161 V (fun i => (ch i).auxDef_10777),
    h_step_24819, inferInstance, inferInstance,
    of_scheme_compact_lem .., inferInstance,
    surjective_of_scheme_i_sup_lem_2 V _ hcov, rfl, ?_, ?_⟩
  · have h_step_17371 : IsPullback (Limits.Sigma.map fun i => (ch i).aux_sym_8220)
        ((schemeDef_161 V fun i => (ch i).auxDef_10777) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).fld_1552) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).aux_sym_8220)
          (Limits.Sigma.desc fun i => ((ch i).auxDef_10777).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).fld_1552) G.emb :=
        of_scheme_lem_97 G.emb (fun i => (ch i).aux_sym_2645)
          (fun i => ((ch i).auxDef_10777).toScheme) (fun i => (ch i).aux_sym_8220)
          (fun i => ((ch i).auxDef_10777).ι ≫ u) (fun i => (ch i).fld_1552)
          (fun i => (ch i).isPullback)
      have h_step_24173 : (Limits.Sigma.desc fun i => ((ch i).auxDef_10777).ι ≫ u)
          = (schemeDef_161 V fun i => (ch i).auxDef_10777) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [h_step_24173] at h0
    have h_step_25163 : Smooth (Limits.Sigma.desc fun i => (ch i).fld_1552) :=
      of_scheme_lem_17 _ fun i => (ch i).fld_145
    have h_step_7528 : (Limits.Sigma.desc fun i => (ch i).fld_1552) ≫ G.aux_sym_4708
        = Limits.Sigma.desc fun i => (ch i).aux_sym_4708 := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have h_step_9682 :
        Smooth ((Limits.Sigma.desc fun i => (ch i).fld_1552) ≫ G.aux_sym_4708) := by
      rw [h_step_7528]
      exact of_scheme_lem_17 _ fun i => (ch i).fld_1095
    have h_step_37120 :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).fld_1552) ≫ G.aux_sym_4708) := by
      rw [h_step_7528]
      exact of_scheme_lem_168 _ fun i => (ch i).fld_1483
    have h_step_8466 : IsAffine (∐ fun i => (ch i).aux_sym_2645) := inferInstance
    have h_step_42844 : CompactSpace ↥(∐ fun i => (ch i).aux_sym_2645) := inferInstance
    have h_step_9671 :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).fld_1552) ≫ G.aux_sym_4708) :=
      of_scheme_compact_lem ..
    have h_step_23061 : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).aux_sym_8220) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_step_17371.flip G.fld_441
    have h_step_23954 : QuasiCompact G.emb := inferInstance
    have h_step_53654 : QuasiCompact (Limits.Sigma.map fun i => (ch i).aux_sym_8220) :=
      of_scheme_lem_446 h_step_17371.flip
    have h_step_23854 : Flat (Limits.Sigma.desc fun i => (ch i).fld_1552) :=
      of_scheme_lem_100 _ fun i => inferInstance
    have h_step_11177 : (Limits.Sigma.map fun i => (ch i).aux_sym_8220).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).fld_1552) :=
      comap_eq_of_scheme_lem_39 h_step_17371.flip
    have h_step_46023 : AuxNs2963 (Limits.Sigma.map fun i => (ch i).aux_sym_8220).ker := by
      rw [h_step_11177]
      exact AuxNs2963.comap_of_scheme_sheaf_lem_103 G.fld_1829 _
    have h_step_36018 : (Limits.Sigma.map fun i => (ch i).aux_sym_8220) ≫
        ((Limits.Sigma.desc fun i => (ch i).fld_1552) ≫ G.aux_sym_4708)
        = (schemeDef_161 V fun i => (ch i).auxDef_10777) ≫ aux_sym_1632 := by
      rw [← Category.assoc, h_step_17371.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨schemeSheafListDef_25 (∐ fun i => (ch i).aux_sym_2645)
        ((Limits.Sigma.desc fun i => (ch i).fld_1552) ≫ G.aux_sym_4708)
        (Limits.Sigma.map fun i => (ch i).aux_sym_8220) h_step_46023 h_step_36018 (h_step_52795 _ _ h_step_9682),
      Limits.Sigma.desc fun i => (ch i).fld_1552, ⟨?_⟩, h_step_25163, rfl, h_step_17371⟩
    have hpres : ∀ i, ∃ σ : (ch i).aux_sym_2645 ⟶ schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ schemeDef_189 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).aux_sym_4708 ∧
        AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.fld_1943 + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ h_step_21495 h_step_30859 h_step_13536 using hpres
    have h_step_38503 : ∀ i, IsClosedImmersion (σ i) := h_step_21495
    have h_step_14326 :
        IsClosedImmersion (schemeDef_253 k (P.dim + N + 1) e (fun i => (ch i).aux_sym_2645) σ) :=
      of_scheme_lem_230 k (P.dim + N + 1) e he (fun i => (ch i).aux_sym_2645) σ
    have h_step_28084 :
        IsClosedImmersion (schemeDef_212 k (P.dim + N + 1) e (fun i => (ch i).aux_sym_2645) σ) :=
      inferInstance
    refine ⟨P.fld_1943 + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      schemeDef_212 k (P.dim + N + 1) e (fun i => (ch i).aux_sym_2645) σ, by omega, by omega,
      h_step_28084, ?_, ?_⟩
    · refine eq_of_scheme_lem_165 k (P.dim + N + 1) e (fun i => (ch i).aux_sym_2645) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).aux_sym_2645) i ≫
          ((Limits.Sigma.desc fun j => (ch j).fld_1552) ≫ G.aux_sym_4708) =
          σ i ≫ schemeDef_189 k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, h_step_30859 i]
    · exact of_scheme_lem_141 aux_sym_4595 k (P.dim + N + 1)
        (P.fld_1943 + (N - r) + 1) e he (fun i => (ch i).aux_sym_2645) σ h_step_13536
  · have h_step_26367 : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func)))
        (schemeDef_161 V fun i => (ch i).auxDef_10777)
        (schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) H.emb :=
      of_scheme_lem_97 H.emb
        (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).auxDef_10777).toScheme)
        (fun i => H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func))
        (fun i => ((ch i).auxDef_10777).ι)
        (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).aux_lem_8748)
    have h_step_10632 : Smooth (schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) :=
      of_scheme_lem_17 _ fun i => inferInstance
    have h_step_24970 : LocallyOfFiniteType
        (schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) :=
      inferInstance
    have h_step_54188 : Flat (schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) :=
      of_scheme_lem_100 _ fun i => inferInstance
    have h_step_39275 : IsAffine (schemeDef_241 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) :=
      of_scheme_lem_150 H.aux_sym_2645 _ fun i =>
        (isAffineOpen_top H.aux_sym_2645).basicOpen ((ch i).func)
    have h_step_29061 :
        CompactSpace ↥(schemeDef_241 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) :=
      inferInstance
    have h_step_11058 : Smooth
        ((schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) ≫
          H.aux_sym_4708) := inferInstance
    have h_step_19477 : LocallyOfFiniteType
        ((schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) ≫
          H.aux_sym_4708) := inferInstance
    have h_step_14748 : QuasiCompact
        ((schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) ≫
          H.aux_sym_4708) := of_scheme_compact_lem ..
    have h_step_53632 : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_step_26367.flip H.fld_441
    have h_step_4436 : QuasiCompact H.emb := inferInstance
    have h_step_16377 : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func))) :=
      of_scheme_lem_446 h_step_26367.flip
    have h_step_5819 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) :=
      comap_eq_of_scheme_lem_39 h_step_26367.flip
    have h_step_44403 : AuxNs2963
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func))).ker := by
      rw [h_step_5819]
      exact AuxNs2963.comap_of_scheme_sheaf_lem_103 H.fld_1829 _
    have h_step_24037 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func))) ≫
          ((schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) ≫
            H.aux_sym_4708)
          = (schemeDef_161 V fun i => (ch i).auxDef_10777) ≫ aux_sym_1632 := by
      rw [← Category.assoc, h_step_26367.w, Category.assoc, H.comp_eq]
    refine ⟨schemeSheafListDef_25
        (schemeDef_241 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func))
        ((schemeDef_161 H.aux_sym_2645 fun i => H.aux_sym_2645.basicOpen ((ch i).func)) ≫ H.aux_sym_4708)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.aux_sym_2645.basicOpen ((ch i).func)))
        h_step_44403 h_step_24037 (h_step_52795 _ _ h_step_11058),
      schemeDef_161 H.aux_sym_2645 (fun i => H.aux_sym_2645.basicOpen ((ch i).func)), ⟨?_⟩, h_step_10632, rfl,
      h_step_26367⟩
    have h_step_54987 : ∀ i, IsClosedImmersion
        (schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have h_step_38564 : ∀ i,
        (schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            schemeDef_189 k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.aux_sym_2645.basicOpen ((ch i).func)).ι ≫ H.aux_sym_4708 := by
      intro i
      rw [Category.assoc, scheme_lem_88]
      exact of_scheme_lem_197 k Q.dim Q.toAffine ((ch i).func) H.aux_sym_4708
        Q.fld_2025
    have h_step_14611 : ∀ i,
        AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.fld_1943 + 1) :=
      fun i => scheme_lem_55 aux_sym_4595 k Q.dim Q.fld_1943 Q.toAffine
        ((ch i).func) Q.h_step_14464
    have h_step_41358 : IsClosedImmersion
        (schemeDef_253 k (Q.dim + 1) e (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
          (fun i => schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      of_scheme_lem_230 k (Q.dim + 1) e he
        (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have h_step_17635 : IsClosedImmersion
        (schemeDef_212 k (Q.dim + 1) e (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
          (fun i => schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.fld_1943 + 1 + 1, Q.dim + 1 + 1,
      schemeDef_212 k (Q.dim + 1) e (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, h_step_17635, ?_, ?_⟩
    · refine eq_of_scheme_lem_165 k (Q.dim + 1) e
        (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.aux_sym_2645.basicOpen ((ch j).func)).toScheme) i ≫
          ((schemeDef_161 H.aux_sym_2645 fun j => H.aux_sym_2645.basicOpen ((ch j).func)) ≫
            H.aux_sym_4708) =
          (schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            schemeDef_189 k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [h_step_38564 i]
      simp
    · exact of_scheme_lem_141 aux_sym_4595 k (Q.dim + 1) (Q.fld_1943 + 1) e he
        (fun i => (H.aux_sym_2645.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeDef_240 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemeDef_40 (auxDef_5605.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        h_step_14611

theorem scheme_eq_lem_43
    (hS : schemeDef_139.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_step_52795 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → AuxNs918 q [])
    (Y V : Scheme.{u}) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_1632] [AlgebraicGeometry.QuasiCompact aux_sym_1632]
    (G : AuxNs5119 k Y aux_sym_9633) (P : AuxNs3935 G)
    (H : AuxNs5119 k V aux_sym_1632) (Q : AuxNs3935 H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ aux_sym_9633 = aux_sym_1632) :
    ∃ (V'' : Scheme.{u}) (h_step_19306 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_step_19306 ∧ AlgebraicGeometry.QuasiCompact h_step_19306 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ aux_sym_1632 = h_step_19306 ∧
      (∃ (G' : AuxNs5119 k V'' h_step_19306) (f : G'.aux_sym_2645 ⟶ G.aux_sym_2645),
        Nonempty (AuxNs3935 G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.aux_sym_4708 = G'.aux_sym_4708 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : AuxNs5119 k V'' h_step_19306) (g : H'.aux_sym_2645 ⟶ H.aux_sym_2645),
        Nonempty (AuxNs3935 H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.aux_sym_4708 = H'.aux_sym_4708 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_step_45957 : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (SchemeStruct4 P H u r y) := fun y =>
    nonempty_of_scheme_lem_7 hS aux_sym_4595 k Y V aux_sym_9633 aux_sym_1632 G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.auxDef_10777) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.auxDef_10777).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine scheme_eq_of_i_sup_lem aux_sym_4595 k h_step_52795 Y V aux_sym_9633 aux_sym_1632 G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

end AuxNs6572

end
