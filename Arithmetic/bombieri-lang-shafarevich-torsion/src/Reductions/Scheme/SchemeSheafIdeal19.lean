import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal26
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeContinuousIUnionMem
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafSubmoduleEq8
import Reductions.Scheme.SchemeSheafIUnion
import Reductions.Scheme.SchemeSheafContinuousDefs
import Reductions.Scheme.SchemeSheafContinuous
import Reductions.Scheme.SchemeSheafComap3
import Reductions.Scheme.SchemeSheafSubmoduleLe
import Reductions.Scheme.SchemeSheafComap11
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom8
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList31
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeMod12
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafListEq25
import Reductions.Scheme.SchemeSheafContinuousNonempty
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace AuxNs2584

def schemeDef_92 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) (t : ℕ) :
    (schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 t ⟶ Spec (CommRingCat.of k) :=
  (schemeDef_185 k Y aux_sym_9633 D A).schemeDef_134 t

theorem eq_of_scheme_lem_532 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) (t : ℕ) :
    schemeDef_92 k Y aux_sym_9633 D A t = (schemeDef_185 k Y aux_sym_9633 D A).schemeDef_134 t :=
  rfl

theorem subset_of_scheme_lem_6 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs3914 k Y aux_sym_9633) (t : ℕ)
    {C : Set ↥(S.schemeDef_270 t)} (hC : C ∈ S.auxDef_7070 t) :
    C ⊆ S.iUnionDef_7 t := by
  rw [AuxNs3914.i_union_eq_lem_14]
  exact Set.subset_sUnion_of_mem hC

theorem eq_of_scheme_lem_280 {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, h_step_55898⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, h_step_16012⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, h_step_16012, h_step_55898, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, h_step_55898, h_step_16012, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, h_step_55898⟩

theorem scheme_comap_lem_6 {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := AuxNs6572.of_scheme_lem_446 H
  exact AuxNs6572.comap_eq_of_scheme_lem_39 H

private theorem of_scheme_lem_390 {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem of_scheme_lem_482 {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine of_scheme_lem_390 e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem scheme_eq_lem_45 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem aux_lem_5704 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : AuxNs6572.AuxNs1599 p I E) (hI : AuxNs6572.AuxNs2963 I) :
    ∀ i : ℕ, i ≤ s.toAuxStruct71.length → AuxNs6572.AuxNs2963 (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toAuxStruct71.isoZero.hom := by
      rw [s.aux_sym_3230, AuxNs6572.AuxStruct71.aux_eq_lem_621]
    rw [h0]
    exact AuxNs6572.comap_of_scheme_sheaf_lem_44 s.toAuxStruct71.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toAuxStruct71.length := hi
    have aux_sym_6778 : (s.toAuxStruct71.center i).comap (s.toAuxStruct71.aux_sym_1013 i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toAuxStruct71.aux_sym_1013 i) := by
      have h2 := s.fld_2193 i hi'
      rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_77] at h2
      rw [pow_one]
      exact h2
    exact AuxNs6572.of_scheme_sheaf_lem_279 AuxNs6572.aux_lem_22218
      (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i)
      (s.toAuxStruct71.aux_lem_28122 i hi') 1 (s.ideal i) (s.ideal (i + 1)) aux_sym_6778
      (ih (Nat.le_of_succ_le hi))

theorem of_scheme_sheaf_lem_88 {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (h_step_35614 : AuxNs6572.AuxNs3813 W p I 1 Mem Z)
    (T : Set ↥W) (h_step_19373 : IsClosed T) (h_step_4537 : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (h_step_45398 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, h_step_19373⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (h_step_43093 : ∀ z ∈ T, schemeSheafComapDef_15 I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, h_step_19373⟩ : TopologicalSpace.Closeds ↥W)) z)
    (aux_sym_2202 : x ∈ (Z.support : Set ↥W)) : False := by
  have h_step_37681 := of_scheme_sheaf_lem_90
    (h_step_35614.comap_of_scheme_sheaf_lem_61 (⊤ : W.Opens).ι)
  refine of_scheme_sheaf_lem_37 aux_lem_9348 aux_lem_31991 p I Z 1 Mem
    ⟨T, ξ, x, h_step_19373, h_step_4537, hξ, hx⟩ ⊤ ?_ h_step_37681 hp rfl ?_ hcomp hxi hdisj ?_ aux_sym_2202
  · simp
  · rw [scheme_sheaf_eq_lem_7]
    exact h_step_45398
  · intro z hz
    rw [scheme_sheaf_eq_lem_7]
    exact h_step_43093 z hz

private theorem of_scheme_lem_440 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (S : AuxNs3914 k Y aux_sym_9633) (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) :
    AlgebraicGeometry.Smooth (S.auxDef_6486 0 ≫ S.schemeDef_20 0) := by
  have : AlgebraicGeometry.Smooth aux_sym_9633 := aux_sym_4595
  have aux_sym_5181 : AlgebraicGeometry.Scheme.Hom.ker (S.auxDef_6486 0)
      = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.aux_sym_5623.isoZero.inv) := by
    rw [AuxNs3914.aux_eq_lem_14329, Scheme.IdealSheafData.ker_subschemeι,
      AuxNs3914.scheme_eq_lem_71]
  obtain ⟨e, he⟩ :=
    eq_of_scheme_lem_280 (S.auxDef_6486 0) (S.emb ≫ S.aux_sym_5623.isoZero.inv) aux_sym_5181
  have h_step_9727 : S.aux_sym_5623.isoZero.inv ≫ S.schemeDef_20 0 = S.aux_sym_4708 := by
    rw [AuxNs3914.aux_eq_lem_2948, AuxNs6572.AuxStruct71.aux_eq_lem_621,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have key : e.hom ≫ aux_sym_9633 = S.auxDef_6486 0 ≫ S.schemeDef_20 0 := by
    rw [← he]
    simp only [Category.assoc]
    rw [h_step_9727, S.fld_301]
  rw [← key]
  infer_instance

private theorem of_scheme_lem_455 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (S : AuxNs3914 k Y aux_sym_9633)
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (i : ℕ) (hi' : i < S.aux_sym_272)
    (ih' : AlgebraicGeometry.Smooth (S.auxDef_6486 i ≫ S.schemeDef_20 i))
    (aux_sym_446 : ∀ y : ↥(S.schemeDef_270 (i + 1)),
      (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base y) ∉
        ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) :
    AlgebraicGeometry.Smooth (S.auxDef_6486 (i + 1) ≫ S.schemeDef_20 (i + 1)) := by
  have := ih'
  have h_step_22653 : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
    AuxNs3914.aux_lem_20554 S hN i (Nat.le_of_lt hi')
  have h_step_25096 : AlgebraicGeometry.IsReduced (S.schemeDef_270 (i + 1)) :=
    AuxNs3914.aux_lem_20554 S hN (i + 1) hi'
  set U : (S.aux_sym_217 (i + 1)).Opens :=
    (TopologicalSpace.Opens.map (S.aux_sym_771 i).base).obj (S.auxDef_6904 i) with h_step_3418
  have h_step_25699 : (U : Set ↥(S.aux_sym_217 (i + 1))) ⊆
      ⇑(S.aux_sym_771 i).base ⁻¹'
        ((S.auxDef_6904 i : (S.aux_sym_217 i).Opens) : Set ↥(S.aux_sym_217 i)) := fun _ hx => hx
  have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.aux_sym_771 i) :=
    AuxNs3914.scheme_lem_7 S i hi' U h_step_25699
  have h_step_9657 : Set.range ⇑(S.auxDef_6486 (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    exact (S.aux_iff_lem_1710 i _).mpr (aux_sym_446 y)
  set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.auxDef_6486 (i + 1)) h_step_9657 with h_step_45857
  have hj : j ≫ U.ι = S.auxDef_6486 (i + 1) :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
    rw [hj]; infer_instance
  have : AlgebraicGeometry.IsClosedImmersion j :=
    AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
  have hbase : ∀ y : ↥(S.schemeDef_270 (i + 1)),
      U.ι.base (j.base y) = (S.auxDef_6486 (i + 1)).base y := by
    intro y
    rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
  have h_step_18125 : ∀ y : ↥(S.schemeDef_270 (i + 1)),
      (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base y)
        = (S.auxDef_6486 i).base ((S.auxDef_9120 i).base y) := by
    intro y
    have h : (S.auxDef_9120 i ≫ S.auxDef_6486 i).base y
        = (S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i).base y := by
      rw [S.aux_eq_lem_12530 i]
    exact h.symm
  set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.aux_sym_771 i).base ⁻¹'
      (((S.schemeSheafDef_64 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
        Set ↥(S.aux_sym_217 i)) with hpre
  have h_step_1433 : IsClosed pre := by
    rw [hpre]
    exact (S.schemeSheafDef_64 i).support.2.preimage
      (U.ι ≫ S.aux_sym_771 i).base.hom.continuous
  have h_step_35824 : S.schemeSheafDef_64 i = AlgebraicGeometry.Scheme.Hom.ker (S.auxDef_6486 i) := by
    rw [AuxNs3914.aux_eq_lem_14329, Scheme.IdealSheafData.ker_subschemeι]
  have h1 : Scheme.IdealSheafData.vanishingIdeal
      ((S.schemeSheafDef_64 i).support) = S.schemeSheafDef_64 i := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support, h_step_35824]
    exact scheme_eq_lem_45 (S.auxDef_6486 i)
  have h_step_7729 : (S.schemeSheafDef_64 i).comap (U.ι ≫ S.aux_sym_771 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_step_1433⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
    calc (S.schemeSheafDef_64 i).comap (U.ι ≫ S.aux_sym_771 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            ((S.schemeSheafDef_64 i).support)).comap (U.ι ≫ S.aux_sym_771 i) := by rw [h1]
      _ = Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, h_step_1433⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
          scheme_sheaf_lem_9 (U.ι ≫ S.aux_sym_771 i) _ _ rfl
  have h_step_21002 : Set.range ⇑j.base = pre := by
    rw [hpre]
    ext z
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (U.ι ≫ S.aux_sym_771 i).base (j.base y)
          = (S.aux_sym_771 i).base (U.ι.base (j.base y)) from rfl, hbase y, h_step_18125 y,
        ← Scheme.IdealSheafData.range_subschemeι (S.schemeSheafDef_64 i)]
      exact ⟨(S.auxDef_9120 i).base y, rfl⟩
    · intro hz
      have h_step_25586 : U.ι.base z ∈ ((U : (S.aux_sym_217 (i + 1)).Opens) :
          Set ↥(S.aux_sym_217 (i + 1))) := by
        rw [← Scheme.Opens.range_ι U]
        exact ⟨z, rfl⟩
      have hnc : (S.aux_sym_771 i).base (U.ι.base z) ∉
          (((S.sheafDef_18 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
            Set ↥(S.aux_sym_217 i)) :=
        (S.aux_iff_lem_1710 i _).mp (h_step_25699 h_step_25586)
      have aux_sym_7472 : (S.aux_sym_771 i).base (U.ι.base z) ∈
          (((S.schemeSheafDef_64 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
            Set ↥(S.aux_sym_217 i)) := hz
      have h_step_12771 : Set.range ⇑(S.auxDef_6486 (i + 1)).base
          = closure (⇑(S.aux_sym_771 i).base ⁻¹'
              ((((S.schemeSheafDef_64 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
                  Set ↥(S.aux_sym_217 i)) \
                (((S.sheafDef_18 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
                  Set ↥(S.aux_sym_217 i)))) :=
        AuxNs3914.aux_lem_22613 S hN i hi'
      have hx : U.ι.base z ∈ Set.range ⇑(S.auxDef_6486 (i + 1)).base := by
        rw [h_step_12771]
        exact subset_closure ⟨aux_sym_7472, hnc⟩
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      apply U.ι.isOpenEmbedding.injective
      rw [hbase w, hw]
  have h_step_26123 : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, h_step_1433⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
        = pre := by
    rw [AuxNs6572.eq_of_scheme_sheaf_lem_375,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨pre, h_step_1433⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.scheme_sheaf_lem_2 _ _
  obtain ⟨e, he⟩ := AuxNs6572.eq_of_scheme_lem_414 j
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, h_step_1433⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
    (h_step_21002.trans h_step_26123.symm)
  have h_step_46917 : AlgebraicGeometry.Smooth
      ((S.schemeSheafDef_64 i).subschemeι ≫ S.schemeDef_20 i) := by
    rw [← AuxNs3914.aux_eq_lem_14329]
    exact ih'
  have h_step_40036 := comap_of_scheme_sheaf_lem_72
    (U.ι ≫ S.aux_sym_771 i) (S.schemeSheafDef_64 i) (S.schemeDef_20 i) h_step_46917
  rw [h_step_7729] at h_step_40036
  have h_step_21305 : S.aux_sym_771 i ≫ S.schemeDef_20 i = S.schemeDef_20 (i + 1) := by
    rw [AuxNs3914.aux_eq_lem_2948, AuxNs3914.aux_eq_lem_2948, ← Category.assoc,
      ← AuxNs6572.AuxStruct71.aux_eq_lem_14680]
  have hgoal : S.auxDef_6486 (i + 1) ≫ S.schemeDef_20 (i + 1)
      = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_step_1433⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
          ≫ ((U.ι ≫ S.aux_sym_771 i) ≫ S.schemeDef_20 i)) := by
    rw [← hj, ← h_step_21305, ← he]
    simp only [Category.assoc]
  rw [hgoal]
  have := h_step_40036
  infer_instance

private theorem scheme_sheaf_le_lem_4
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (h_step_26719 : ∀ C₁ C₂ : Set ↥((D.auxDef_5775 A).schemeDef_270 0),
      C₁ ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 0) →
      C₂ ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.auxDef_5775 A).schemeDef_270 s),
        (D.auxDef_5775 A).auxDef_132 s (((D.auxDef_5775 A).auxDef_6486 s).base y)) →
      t ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ C : Set ↥((D.auxDef_5775 A).schemeDef_270 t),
        C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 t) →
        ∀ h_step_42087 : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C),
        ∀ x : ↥((D.auxDef_5775 A).aux_sym_217 t),
          x ∈ ⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C →
          schemeSheafComapDef_15 ((schemeDef_185 k Y aux_sym_9633 D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C, h_step_42087⟩ :
                TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ _ C hC h_step_42087 x hx
    classical
    have h_step_46910 : TopologicalSpace.NoetherianSpace ↥((D.auxDef_5775 A).schemeDef_270 0) :=
      (D.auxDef_5775 A).aux_sym_4934 (aux_le_lem_7975 D A) 0
        (Nat.zero_le _)
    have h_step_13798 := (D.auxDef_5775 A).aux_sym_7417 0
    have h_step_47618 : IsClosed (Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base) := h_step_13798.isClosed_range
    have h_step_26498 := scheme_sheaf_lem_16 D A h_step_47618
    obtain ⟨aux_sym_9380, h_step_23683⟩ : ∃ B : Set ↥((D.auxDef_5775 A).aux_sym_217 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 0) \ {C}),
          ⇑((D.auxDef_5775 A).auxDef_6486 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have h_step_51545 : IsClosed aux_sym_9380 := by
      rw [h_step_23683]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        h_step_13798.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ aux_sym_9380ᶜ := by
      intro hmem
      rw [h_step_23683] at hmem
      obtain ⟨C'', h_step_9597, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, h_step_39100, hz⟩ := hxim
      obtain ⟨w, h_step_52511, hw⟩ := hx
      have hzw : z = w := h_step_13798.injective (hz.trans hw.symm)
      rw [hzw] at h_step_39100
      have aux_sym_8036 : C'' ≠ C := fun h => h_step_9597.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp (h_step_26719 C'' C h_step_9597.1 hC aux_sym_8036) h_step_39100 h_step_52511
    have h_step_7444 : (Set.range ⇑((D.auxDef_5775 A).auxDef_6486 0).base) ∩ aux_sym_9380ᶜ
        = (⇑((D.auxDef_5775 A).auxDef_6486 0).base '' C) ∩ aux_sym_9380ᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [h_step_23683]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, h_step_52511, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [h_step_26498]
    exact scheme_sheaf_lem_12 _ _ ⟨aux_sym_9380ᶜ, h_step_51545.isOpen_compl⟩ _ hxU h_step_7444
  | succ i ih =>
    intro aux_sym_446 hi C hC h_step_42087 x hx
    classical
    have hN := aux_le_lem_7975 D A
    have hi' : i < (D.auxDef_5775 A).aux_sym_272 := Nat.lt_of_succ_le hi
    have hilt : i < (schemeDef_185 k Y aux_sym_9633 D A).length := hi'
    obtain ⟨η, h_step_36495⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', h_step_53768, aux_sym_600, _⟩ :=
      (D.auxDef_5775 A).aux_mem_lem_1344 hN i hi' C hC η h_step_36495
    have h_step_47070 : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C') :=
      ((D.auxDef_5775 A).aux_sym_7417 i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ h_step_53768)
    obtain ⟨y, h_step_32025, hxy⟩ := hx
    have h_step_26810 : (D.auxDef_5775 A).auxDef_132 (i + 1) x := by
      rw [← hxy]
      exact aux_sym_446 (i + 1) le_rfl y
    have hnot := (((D.auxDef_5775 A).aux_iff_lem_1991 i x).mp h_step_26810).1
    have aux_sym_3522 : ((D.auxDef_5775 A).aux_sym_771 i).base x ∈
        ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' :=
      AuxNs3914.aux_mem_lem_412 (D.auxDef_5775 A) i C η h_step_36495
        C' aux_sym_600 x ⟨y, h_step_32025, hxy⟩
    obtain ⟨V, hxV, h_step_46993⟩ := (comap_iff_of_scheme_sheaf_lem_9 _ _ _).mp
      (ih (fun s hs => aux_sym_446 s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' h_step_53768 h_step_47070 _ aux_sym_3522)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.auxDef_5775 A).aux_sym_217 i).Opens, V' = V := ⟨V, rfl⟩
    have h_step_4201 : ((D.auxDef_5775 A).aux_sym_771 i).base x ∈ V' := by
      rw [hV']; exact hxV
    have h_step_31024 : ((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C', h_step_47070⟩ :
              TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i))).comap V'.ι := by
      rw [hV']; exact h_step_46993
    obtain ⟨U, h_step_6651⟩ : ∃ U : ((D.auxDef_5775 A).aux_sym_217 (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.auxDef_5775 A).aux_sym_771 i).base).obj
          (V' ⊓ (D.auxDef_5775 A).auxDef_6904 i) := ⟨_, rfl⟩
    have h_step_25699 : (U : Set ↥((D.auxDef_5775 A).aux_sym_217 (i + 1))) ⊆
        ⇑((D.auxDef_5775 A).aux_sym_771 i).base ⁻¹'
          (((D.auxDef_5775 A).auxDef_6904 i : ((D.auxDef_5775 A).aux_sym_217 i).Opens) :
            Set ↥((D.auxDef_5775 A).aux_sym_217 i)) := by
      rw [h_step_6651]
      intro z hz
      exact hz.2
    have h_step_43743 : ∀ z : ↥U, ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base z) ∉
        (((D.auxDef_5775 A).sheafDef_18 i).support :
          Set ↥((D.auxDef_5775 A).aux_sym_217 i)) := by
      intro z
      exact h_step_25699 z.2
    have hxU : x ∈ U := by
      rw [h_step_6651]
      exact ⟨h_step_4201, ((D.auxDef_5775 A).aux_iff_lem_1710 i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) :=
      AuxNs3914.scheme_lem_7 (D.auxDef_5775 A) i hi' U h_step_25699
    have h_step_36500 : ((schemeDef_185 k Y aux_sym_9633 D A).aux_decl_737 i).comap U.ι = ⊤ := by
      refine AuxNs6572.comap_eq_of_scheme_sheaf_lem_174 _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(schemeDef_185 k Y aux_sym_9633 D A).comap_eq_lem_22 i] at hmem
      exact absurd (mem_of_scheme_sheaf_lem_14
        ((schemeDef_185 k Y aux_sym_9633 D A).aux_sym_1013 i) _ z hmem) (h_step_25699 hz)
    have aux_sym_5952 : ((schemeDef_185 k Y aux_sym_9633 D A).ideal (i + 1)).comap U.ι
        = ((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap
            (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) :=
      comap_eq_of_scheme_sheaf_lem_93 _ U _ _ _
        ((schemeDef_185 k Y aux_sym_9633 D A).fld_2193 i hilt) h_step_36500
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.auxDef_5775 A).aux_sym_771 i).base).obj V' := by
      rw [h_step_6651]
      intro z hz
      exact hz.1
    have h_step_21239 : ((schemeDef_185 k Y aux_sym_9633 D A).ideal i).comap
          (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C', h_step_47070⟩ :
              TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i))).comap
            (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_20
        ((D.auxDef_5775 A).aux_sym_771 i) V' U hle _ _ h_step_31024
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C', h_step_47070⟩ :
            TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 i))).comap
          (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i)
        = Scheme.IdealSheafData.vanishingIdeal
            (AuxNs6572.schemeDef_262 U.ι
              (⟨⇑((D.auxDef_5775 A).auxDef_6486 (i + 1)).base '' C, h_step_42087⟩ :
                TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 (i + 1)))) := by
      refine AuxNs6572.scheme_sheaf_eq_lem_14
        (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base z
          = ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base z) := rfl
      have hiff := AuxNs3914.aux_iff_lem_318
        (D.auxDef_5775 A) hN i hi' C η h_step_36495 C' aux_sym_600 (U.ι.base z) (h_step_43743 z)
      constructor
      · intro hz
        have aux_sym_10234 : U.ι.base z ∈ ⇑((D.auxDef_5775 A).auxDef_6486 (i + 1)).base '' C := hz
        have hz2 : ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base z)
            ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := hiff.mpr aux_sym_10234
        have hz3 : (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base z
            ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have aux_sym_10234 : (U.ι ≫ (D.auxDef_5775 A).aux_sym_771 i).base z
            ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := hz
        have hz2 : ((D.auxDef_5775 A).aux_sym_771 i).base (U.ι.base z)
            ∈ ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' := by
          rw [← hcb]; exact aux_sym_10234
        exact hiff.mp hz2
    refine (comap_iff_of_scheme_sheaf_lem_9 _ _ _).mpr ⟨U, hxU, ?_⟩
    exact aux_sym_5952.trans (h_step_21239.trans (hLHS.trans
      (AuxNs6572.scheme_sheaf_lem_9 U.ι
        (⟨⇑((D.auxDef_5775 A).auxDef_6486 (i + 1)).base '' C, h_step_42087⟩ :
          TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 (i + 1)))).symm))

private theorem scheme_sheaf_lem_14
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (t : ℕ) (ht : t ≤ (D.auxDef_5775 A).aux_sym_272)
    (h_step_11058 : AlgebraicGeometry.Smooth
      ((D.auxDef_5775 A).auxDef_6486 t ≫ schemeDef_92 k Y aux_sym_9633 D A t))
    (C : Set ↥((D.auxDef_5775 A).schemeDef_270 t))
    (hC : C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 t))
    (h_step_42087 : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C, h_step_42087⟩ :
            TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 t))).subschemeι ≫
        schemeDef_92 k Y aux_sym_9633 D A t) := by
  have := h_step_11058
  have h_step_30097 : (D.auxDef_5775 A).schemeDef_20 t = schemeDef_92 k Y aux_sym_9633 D A t := rfl
  have h_step_674 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.auxDef_5775 A).auxDef_6486 t ≫ schemeDef_92 k Y aux_sym_9633 D A t) := by
    have h1 := (D.auxDef_5775 A).aux_lem_3424 t ht
    rw [AuxNs6572.AuxNs3914.aux_eq_lem_5145, h_step_30097] at h1
    exact h1
  have hclopen : IsClopen C :=
    AuxNs6572.of_scheme_lem_125
      ((D.auxDef_5775 A).auxDef_6486 t ≫ schemeDef_92 k Y aux_sym_9633 D A t) C hC
  have hsub := AuxNs6572.scheme_sheaf_lem_21
      ((D.auxDef_5775 A).auxDef_6486 t ≫ schemeDef_92 k Y aux_sym_9633 D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.auxDef_5775 A).schemeDef_270 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.scheme_sheaf_lem_2 _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C, h_step_42087⟩ :
          TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.scheme_sheaf_lem_2 _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.auxDef_5775 A).schemeDef_270 t))).subschemeι ≫
          (D.auxDef_5775 A).auxDef_6486 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.auxDef_5775 A).auxDef_6486 t).base '' C, h_step_42087⟩ :
              TopologicalSpace.Closeds ↥((D.auxDef_5775 A).aux_sym_217 t))).subschemeι.base := by
    rw [Scheme.Hom.eq_of_scheme_lem_371, AuxNs6572.eq_of_scheme_sheaf_lem_375,
      AuxNs6572.eq_of_scheme_sheaf_lem_375,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := AuxNs6572.eq_of_scheme_lem_414 _ _ hrange
  exact of_scheme_lem_482 e _ _ _ _ he hsub

private theorem of_scheme_lem_271
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (t : ℕ) (ht : t < (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    (h_step_11058 : AlgebraicGeometry.Smooth
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t ≫
        schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t))
    (aux_sym_446 : ∀ s, s ≤ t →
      ∀ y : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 s),
      (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_132 s
        (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 s).base y))
    (h_step_26719 : ∀ C₁ C₂ :
        Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 0),
      C₁ ∈ irreducibleComponents
        ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (hfr : C ∉ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_7070 t)
    (z : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t)) (hz : z ∈ C) :
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base z ∉
      (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t).support :
        Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t)) := by
  classical
  intro hmem
  have h_step_13798 := (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_7417 t
  have h_step_42087 : IsClosed
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) :=
    h_step_13798.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have h_step_43093 := scheme_sheaf_le_lem_4 D (auxDef_8286 hres h_step_3470) h_step_26719 t aux_sym_446
    (le_of_lt ht) C hC h_step_42087
  have h_step_53671 := scheme_sheaf_lem_14 D
    (auxDef_8286 hres h_step_3470) t (le_of_lt ht) h_step_11058 C hC h_step_42087
  have h_step_32857 : AlgebraicGeometry.Smooth
      (schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) := by
    rw [eq_of_scheme_lem_532]
    exact AuxNs1599.aux_lem_22090
      (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)) t (le_of_lt ht)
  have hspec := (AuxNs4980.aux_le_lem_2816 (auxDef_8794 hres) hB
      (schemeDef_59 D.aux_sym_2645)).cert
      (schemeSheafListDef_48 k D.aux_sym_2645 D.aux_sym_4708 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (of_scheme_sheaf_lem_151 k D.aux_sym_2645 D.aux_sym_4708
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.fld_1829 [] D.sheaf_list_fld)
      (le_of_eq (eq_of_scheme_sheaf_lem_145 k D.aux_sym_2645 D.aux_sym_4708
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have h_step_35614 : AuxNs6572.AuxNs3813
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t)
      (schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t)
      ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t) 1
      (⋃ E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary t,
        (E.support :
          Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t)))
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t) := hspec
  have hgen : IsGenericPoint
      (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base η)
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) :=
    AuxNs6572.aux_lem_7632 h_step_13798 hη
  have hirr : IsIrreducible
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) :=
    hC.1.image _ h_step_13798.continuous.continuousOn
  have h_step_34490 :
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) ⊆
      ((((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t).support) :
        Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t)) := by
    refine subset_of_scheme_sheaf_lem_34 aux_lem_9348 _ _ _ h_step_42087 ?_
    intro x hx
    rw [scheme_sheaf_eq_lem_7]
    exact h_step_43093 x hx
  have hnz : AuxNs6572.AuxNs2963
      ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t) :=
    aux_lem_5704 (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470))
      D.fld_1829 t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t),
      ¬ E ⊆ (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) := by
    intro E hE h_step_55409
    exact (AuxNs6572.iff_of_scheme_sheaf_lem _).1 hnz E hE (h_step_55409.trans h_step_34490)
  have hxi : ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base η ∉
      ((((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t).support) :
        Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t)) :=
    (D.auxDef_5775
      (auxDef_8286 hres h_step_3470)).aux_lem_14645 t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C)
      (⋃ E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary t,
        (E.support :
          Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, h_step_52511, rfl⟩ ha
    obtain ⟨E, hE, h_step_52434⟩ := Set.mem_iUnion₂.mp ha
    exact of_sheaf_lem_18 D (auxDef_8286 hres h_step_3470) t
      (le_of_lt ht) E hE _ h_step_52434 (aux_sym_446 t le_rfl w)
  exact of_scheme_sheaf_lem_88
    (schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) h_step_32857
    ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t)
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t)
    (⋃ E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary t,
      (E.support :
        Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t)))
    h_step_35614
    (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) h_step_42087 hirr
    (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base η)
    (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base z)
    hgen ⟨z, hz, rfl⟩ h_step_53671 hcomp hxi hdisj h_step_43093 hmem

theorem of_scheme_lem_187
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    (y : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t)) :
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_132 t
      (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base y) := by
  classical
  have := aux_sym_4595
  have hN := aux_le_lem_7975 D (auxDef_8286 hres h_step_3470)
  have h_step_18671 : AlgebraicGeometry.Smooth
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 0 ≫
        (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_20 0) :=
    of_scheme_lem_440 (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) aux_sym_4595
  have h_step_26719 : ∀ C₁ C₂ :
        Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 0),
      C₁ ∈ irreducibleComponents
        ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ aux_sym_8036
    exact AuxNs6572.aux_lem_20295 k _ _ h_step_18671 C₁ h₁ C₂ h₂ aux_sym_8036
  have main : ∀ s : ℕ, s ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272 →
      AlgebraicGeometry.Smooth
        ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 s ≫
          (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_20 s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 r),
        (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_132 r
          (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨h_step_18671, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_lem_9804 _
    | succ i ih =>
      intro hi
      have hi' : i < (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272 :=
        Nat.lt_of_succ_le hi
      obtain ⟨h_step_14569, h_step_32868⟩ := ih (Nat.le_of_succ_le hi)
      have h_step_45249 : AlgebraicGeometry.Smooth
          ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 i ≫
            schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) i) := h_step_14569
      have h_step_45022 : ∀ w :
          ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 (i + 1)),
          (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_132 (i + 1)
            (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 (i + 1)).base w) := by
        intro w
        have h_step_29593 : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober h_step_29593.1 (isClosed_of_mem_irreducibleComponents _ h_step_29593)
        obtain ⟨C', h_step_53768, aux_sym_600, hfr⟩ :=
          (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_mem_lem_1344 hN i hi'
            (irreducibleComponent w) h_step_29593 η₁ hη₁
        have hcont : Continuous
            ⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_9120 i).base :=
          ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_9120 i).base.hom.continuous
        have h_step_30199 : closure ({η₁} :
            Set ↥((D.auxDef_5775
              (auxDef_8286 hres h_step_3470)).schemeDef_270 (i + 1))) ⊆
            ⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_9120 i).base ⁻¹'
              closure ({((D.auxDef_5775
                  (auxDef_8286 hres h_step_3470)).auxDef_9120 i).base η₁} :
                Set ↥((D.auxDef_5775
                  (auxDef_8286 hres h_step_3470)).schemeDef_270 i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v aux_sym_6589
          have hv' : v = η₁ := aux_sym_6589
          subst hv'
          exact subset_closure rfl
        have h_step_52511 : w ∈ closure ({η₁} :
            Set ↥((D.auxDef_5775
              (auxDef_8286 hres h_step_3470)).schemeDef_270 (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have h_step_42021 : ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_9120 i).base w
            ∈ C' := by
          have hmm := h_step_30199 h_step_52511
          rw [Set.mem_preimage, aux_sym_600] at hmm
          exact hmm
        have h_step_2030 : ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 i).base
            (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_9120 i).base w)
            = ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_771 i).base
                (((D.auxDef_5775
                  (auxDef_8286 hres h_step_3470)).auxDef_6486 (i + 1)).base w) := by
          have h : (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_9120 i) ≫
              ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 i)).base w
              = (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 (i + 1)) ≫
                ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_771 i)).base w := by
            rw [(D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_eq_lem_12530 i]
          simpa using h
        refine ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_iff_lem_1991 i _).mpr
          ⟨?_, ?_⟩
        · rw [← h_step_2030]
          exact of_scheme_lem_271 hres hB h_step_3470 D i hi'
            h_step_45249 h_step_32868 h_step_26719 C' h_step_53768 hfr _ h_step_42021
        · rw [← h_step_2030]
          exact h_step_32868 i le_rfl _
      refine ⟨of_scheme_lem_455 (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) hN i hi'
        h_step_14569 ?_, ?_⟩
      · intro w
        exact (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_iff_lem_1991 i _).mp
          (h_step_45022 w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | aux_sym_1561
        · exact h_step_32868 r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr aux_sym_1561
          exact h_step_45022 w
  exact (main t ht).2 t le_rfl y

theorem of_scheme_sheaf_lem_313
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    (y : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (E : ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t).IdealSheafData)
    (hE : E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary t) :
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base y ∉
      (E.support :
        Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t)) := by
  intro hx
  exact of_sheaf_lem_18 D (auxDef_8286 hres h_step_3470) t ht E hE _ hx
    (of_scheme_lem_187 hres hB h_step_3470 D aux_sym_4595 t ht y)

end AuxNs2584

end AuxNs6572

end
