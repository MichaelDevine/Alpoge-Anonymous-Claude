import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafContinuous
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHom8
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2584

abbrev schemeDef_185 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    AuxNs1599 D.aux_sym_4708 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.aux_sym_2645 D.aux_sym_4708 (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.fld_1829 [] D.sheaf_list_fld

theorem eq_of_scheme_lem_102 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    (D.auxDef_5775 A).aux_sym_5623 = (schemeDef_185 k Y aux_sym_9633 D A).toAuxStruct71 :=
  D.aux_lem_33061 A

structure SchemeStruct8 (V : schemeSheafDef_34.{u}) (A : schemeSheafListDef_50.{u}) : Prop where
  aux_sym_4934 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
        TopologicalSpace.NoetherianSpace ↥((D.auxDef_5775 A).schemeDef_270 i)
  aux_sym_7417 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
        Topology.IsClosedEmbedding ⇑((D.auxDef_5775 A).auxDef_6486 i).base
  scheme_fld_7 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 i),
      ∀ ξ : ↥((D.auxDef_5775 A).schemeDef_270 i), IsGenericPoint ξ C →
      ∀ E ∈ (schemeDef_185 k Y aux_sym_9633 D A).boundary i,
        ((D.auxDef_5775 A).auxDef_6486 i).base ξ ∉
          (E.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D A).auxDef_136 i))
  scheme_fld_25 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
      [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ),
      i ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ C ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 i),
      ∀ ξ : ↥((D.auxDef_5775 A).schemeDef_270 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C),
        schemeSheafComapDef_15 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
            (V ((D.auxDef_5775 A).aux_sym_217 i)
              ⟨⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C, hC⟩)
            (((D.auxDef_5775 A).auxDef_6486 i).base ξ) ∧
          aux_sym_9990 ((schemeDef_185 k Y aux_sym_9633 D A).ideal i)
            (((D.auxDef_5775 A).auxDef_6486 i).base ξ) = 1

theorem of_scheme_sheaf_lem_103
    {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)]
    (I : (S.aux_sym_217 i).IdealSheafData) (Mem : Set ↥(S.aux_sym_217 i))
    (aux_sym_446 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 i),
      ∀ ξ : ↥(S.schemeDef_270 i), IsGenericPoint ξ C → ((S.auxDef_6486 i).base ξ) ∉ Mem)
    (h_step_43093 : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 i),
      ∀ ξ : ↥(S.schemeDef_270 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.auxDef_6486 i).base '' C),
        schemeSheafComapDef_15 I (V (S.aux_sym_217 i) ⟨⇑(S.auxDef_6486 i).base '' C, hC⟩) ((S.auxDef_6486 i).base ξ) ∧
          aux_sym_9990 I ((S.auxDef_6486 i).base ξ) = 1)
    (h_step_35614 : ∃ q : S.aux_sym_217 i ⟶ Spec (CommRingCat.of k),
      AuxNs3813 (S.aux_sym_217 i) q I 1 Mem (S.sheafDef_18 i))
    {C₁ C₂ : Set ↥(S.schemeDef_270 i)}
    (h₁ : C₁ ∈ S.auxDef_7070 i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.schemeDef_270 i))
    (h₂' : C₂ ∉ S.auxDef_7070 i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := h_step_35614
  have hiso := of_scheme_sheaf_lem_245 (V := V) hV hq
  have h_step_21111 := ((S.aux_iff_lem_1941 i C₁).1 h₁).1
  have h_step_16829 := ((S.aux_iff_lem_1941 i C₁).1 h₁).2
  have h_step_2569 : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ h_step_21111
  have h_step_5447 : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, h_step_37497⟩ := QuasiSober.sober h_step_21111.1 h_step_2569
  obtain ⟨ξ₂, h_step_48828⟩ := QuasiSober.sober h₂.1 h_step_5447
  have h_step_25725 : IsClosed (⇑(S.auxDef_6486 i).base '' C₁) := aux_sym_446.isClosedMap _ h_step_2569
  have h_step_12188 : IsClosed (⇑(S.auxDef_6486 i).base '' C₂) := aux_sym_446.isClosedMap _ h_step_5447
  have h_step_49329 : IsIrreducible (⇑(S.auxDef_6486 i).base '' C₁) :=
    h_step_21111.1.image _ aux_sym_446.continuous.continuousOn
  have h_step_26754 : IsIrreducible (⇑(S.auxDef_6486 i).base '' C₂) :=
    h₂.1.image _ aux_sym_446.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.auxDef_6486 i).base ξ₁) (⇑(S.auxDef_6486 i).base '' C₁) :=
    aux_lem_7632 aux_sym_446 h_step_37497
  have hg2 : IsGenericPoint ((S.auxDef_6486 i).base ξ₂) (⇑(S.auxDef_6486 i).base '' C₂) :=
    aux_lem_7632 aux_sym_446 h_step_48828
  obtain ⟨h_step_3703, h_step_3624⟩ := h_step_43093 C₁ h_step_21111 ξ₁ h_step_37497 h_step_25725
  obtain ⟨h_step_25649, h_step_20751⟩ := h_step_43093 C₂ h₂ ξ₂ h_step_48828 h_step_12188
  have h_step_40853 :
      ((S.auxDef_6486 i).base ξ₂) ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
    intro h_step_8116
    apply h₂'
    rw [S.aux_iff_lem_1941 i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.aux_sym_217 i) (S.sheafDef_18 i))).mp h_step_8116⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.auxDef_6486 i).base '' C₁, ⇑(S.auxDef_6486 i).base '' C₂,
      (S.auxDef_6486 i).base ξ₁, (S.auxDef_6486 i).base ξ₂, (S.auxDef_6486 i).base x,
      h_step_25725, h_step_12188, h_step_49329, h_step_26754, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl h_step_16829 h_step_40853 (hmem C₁ h_step_21111 ξ₁ h_step_37497) (hmem C₂ h₂ ξ₂ h_step_48828) h_step_3703 h_step_3624
    ((iff_of_sheaf_lem_11 I ((S.auxDef_6486 i).base ξ₂)).1 (le_of_eq h_step_20751.symm))

theorem of_scheme_sheaf_lem_278
    {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)]
    (I : (S.aux_sym_217 i).IdealSheafData) (Mem : Set ↥(S.aux_sym_217 i))
    (aux_sym_446 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 i),
      ∀ ξ : ↥(S.schemeDef_270 i), IsGenericPoint ξ C → ((S.auxDef_6486 i).base ξ) ∉ Mem)
    (h_step_43093 : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 i),
      ∀ ξ : ↥(S.schemeDef_270 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.auxDef_6486 i).base '' C),
        schemeSheafComapDef_15 I (V (S.aux_sym_217 i) ⟨⇑(S.auxDef_6486 i).base '' C, hC⟩) ((S.auxDef_6486 i).base ξ) ∧
          aux_sym_9990 I ((S.auxDef_6486 i).base ξ) = 1)
    (h_step_35614 : ∃ q : S.aux_sym_217 i ⟶ Spec (CommRingCat.of k),
      AuxNs3813 (S.aux_sym_217 i) q I 1 Mem (S.sheafDef_18 i)) :
    IsOpen (S.iUnionDef_7 i) := by
  rw [AuxNs3914.i_union_eq_lem_14]
  exact i_union_lem_11 _
    (fun C₁ hC₁ C₂ hC₂ h_step_31594 =>
      of_scheme_sheaf_lem_103 hV S i I Mem aux_sym_446 hmem h_step_43093 h_step_35614 hC₁ hC₂ h_step_31594)

theorem of_scheme_lem_35
    {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    (hind : SchemeStruct8 V (auxDef_8286 hres h_step_3470))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (i : ℕ)
    (hi : i < (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    {C₁ C₂ : Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 i)}
    (h₁ : C₁ ∈ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_7070 i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 i))
    (h₂' : C₂ ∉ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_7070 i) :
    Disjoint C₁ C₂ := by
  have := hind.aux_sym_4934 k Y aux_sym_9633 D i (le_of_lt hi)
  have hspec := (AuxNs4980.aux_le_lem_2816 (auxDef_8794 hres) hB
      (schemeDef_59 D.aux_sym_2645)).cert
      (schemeSheafListDef_48 k D.aux_sym_2645 D.aux_sym_4708 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (of_scheme_sheaf_lem_151 k D.aux_sym_2645 D.aux_sym_4708
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.fld_1829 [] D.sheaf_list_fld)
      (le_of_eq (eq_of_scheme_sheaf_lem_145 k D.aux_sym_2645 D.aux_sym_4708
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine of_scheme_sheaf_lem_103 hV
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) i
    ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal i)
    (⋃ E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary i,
      (E.support : Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 i)))
    (hind.aux_sym_7417 k Y aux_sym_9633 D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.scheme_fld_7 k Y aux_sym_9633 D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.scheme_fld_25 k Y aux_sym_9633 D i (le_of_lt hi)

theorem of_scheme_lem_386
    {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    (hind : SchemeStruct8 V (auxDef_8286 hres h_step_3470))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) :
    AuxNs3914.schemeDef_271 (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) := by
  intro i hi
  have := hind.aux_sym_4934 k Y aux_sym_9633 D i (le_of_lt hi)
  rw [AuxNs3914.i_union_eq_lem_14]
  exact i_union_lem_11 _
    (fun C₁ hC₁ C₂ hC₂ h_step_31594 =>
      of_scheme_lem_35 hV hres hB h_step_3470 hind k Y aux_sym_9633 D i hi hC₁ hC₂ h_step_31594)

theorem aux_lem_20999
    {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    (hind : SchemeStruct8 V (auxDef_8286 hres h_step_3470)) :
    schemeDef_48 (auxDef_8286 hres h_step_3470) := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ D
  exact of_scheme_lem_386 hV hres hB h_step_3470 hind k Y aux_sym_9633 D

end AuxNs2584

end AuxNs6572

end
