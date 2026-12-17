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
import Reductions.Scheme.SchemeSheafIdeal19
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

private theorem le_of_scheme_lem_24
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) :
    ∀ i, i ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272 →
      AlgebraicGeometry.Smooth
        ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 i ≫
          (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_20 i) := by
  have : AlgebraicGeometry.Smooth aux_sym_9633 := aux_sym_4595
  have hN := aux_le_lem_7975 D (auxDef_8286 hres h_step_3470)
  intro i
  induction i with
  | zero =>
      intro _
      set S := D.auxDef_5775 (auxDef_8286 hres h_step_3470) with h_step_34164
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
  | succ i ih =>
      intro hi
      set S := D.auxDef_5775 (auxDef_8286 hres h_step_3470) with h_step_34164
      have hi' : i < S.aux_sym_272 := hi
      have ih' := ih (Nat.le_of_succ_le hi)
      have h_step_22653 : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
        AuxNs3914.aux_lem_20554 S hN i (Nat.le_of_lt hi')
      have h_step_25096 : AlgebraicGeometry.IsReduced (S.schemeDef_270 (i + 1)) :=
        AuxNs3914.aux_lem_20554 S hN (i + 1) hi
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
        exact (S.aux_iff_lem_1710 i _).mpr
          ((S.aux_iff_lem_1991 i _).mp (of_scheme_lem_187 hres hB h_step_3470 D aux_sym_4595 (i + 1) hi y)).1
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

theorem of_scheme_lem_367
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272) :
    AlgebraicGeometry.Smooth
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t ≫
        schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) := by
  have hP : (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_20 t
      = schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t := rfl
  rw [← hP]
  exact le_of_scheme_lem_24 hres hB h_step_3470 D aux_sym_4595 t ht

theorem of_scheme_lem_262
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    {C₁ C₂ : Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t)}
    (h₁ : C₁ ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (aux_sym_8036 : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  AuxNs6572.aux_lem_20295 k _ _
    (of_scheme_lem_367 hres hB h_step_3470 D aux_sym_4595 t ht) C₁ h₁ C₂ h₂ aux_sym_8036

theorem of_scheme_lem_507
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    {C : Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t)}
    (hC : C ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t)) :
    IsClopen C := by
  have h_step_46910 : TopologicalSpace.NoetherianSpace
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t) :=
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_4934
      (aux_le_lem_7975 D (auxDef_8286 hres h_step_3470)) t ht
  have hsep : ∀ C₁ ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t),
      ∀ C₂ ∈ irreducibleComponents
        ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t),
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hx
    by_contra aux_sym_8036
    obtain ⟨x, hx₁, hx₂⟩ := hx
    exact Set.disjoint_left.mp
      (of_scheme_lem_262 hres hB h_step_3470 D aux_sym_4595 t ht h₁ h₂ aux_sym_8036) hx₁ hx₂
  have hopen : IsOpen (⋃₀ ({C} :
      Set (Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t)))) :=
    AuxNs6572.i_union_lem_12 hsep (by
      intro C' hC'
      obtain rfl : C' = C := Set.mem_singleton_iff.mp hC'
      exact hC)
  rw [Set.sUnion_singleton] at hopen
  exact ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩

theorem scheme_sheaf_lem_6
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    (C : Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (h_step_42087 : IsClosed
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C, h_step_42087⟩ :
            TopologicalSpace.Closeds
              ↥((D.auxDef_5775
                (auxDef_8286 hres h_step_3470)).aux_sym_217 t))).subschemeι ≫
        schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) := by
  have hclopen : IsClopen C :=
    of_scheme_lem_507 hres hB h_step_3470 D aux_sym_4595 t ht hC
  have h_step_11058 : AlgebraicGeometry.Smooth
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t ≫
        schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) :=
    of_scheme_lem_367 hres hB h_step_3470 D aux_sym_4595 t ht
  have h_step_30097 : (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_20 t
      = schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t := rfl
  have h_step_674 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t ≫
        schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) := by
    have h1 :=
      (D.auxDef_5775
        (auxDef_8286 hres h_step_3470)).aux_lem_3424 t ht
    rw [AuxNs6572.AuxNs3914.aux_eq_lem_5145, h_step_30097] at h1
    exact h1
  have hsub := AuxNs6572.scheme_sheaf_lem_21
      ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t ≫
        schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.auxDef_5775
              (auxDef_8286 hres h_step_3470)).schemeDef_270 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.scheme_sheaf_lem_2 _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C, h_step_42087⟩ :
          TopologicalSpace.Closeds
            ↥((D.auxDef_5775
              (auxDef_8286 hres h_step_3470)).aux_sym_217 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.scheme_sheaf_lem_2 _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.auxDef_5775
                  (auxDef_8286 hres h_step_3470)).schemeDef_270 t))).subschemeι ≫
          (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
                C, h_step_42087⟩ :
              TopologicalSpace.Closeds
                ↥((D.auxDef_5775
                  (auxDef_8286 hres h_step_3470)).aux_sym_217 t))).subschemeι.base := by
    rw [Scheme.Hom.eq_of_scheme_lem_371, AuxNs6572.eq_of_scheme_sheaf_lem_375,
      AuxNs6572.eq_of_scheme_sheaf_lem_375,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := AuxNs6572.eq_of_scheme_lem_414 _ _ hrange
  exact of_scheme_lem_482 e _ _ _ _ he hsub

private theorem scheme_sheaf_le_lem
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u})
    (h_step_36823 : ∀ (s : ℕ), s ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ y : ↥((D.auxDef_5775 A).schemeDef_270 s),
        (D.auxDef_5775 A).auxDef_132 s (((D.auxDef_5775 A).auxDef_6486 s).base y))
    (h_step_50560 : ∀ (s : ℕ), s ≤ (D.auxDef_5775 A).aux_sym_272 →
      ∀ C₁ C₂ : Set ↥((D.auxDef_5775 A).schemeDef_270 s),
        C₁ ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 s) →
        C₂ ∈ irreducibleComponents ↥((D.auxDef_5775 A).schemeDef_270 s) →
        C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ), t ≤ (D.auxDef_5775 A).aux_sym_272 →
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
    intro _ C hC h_step_42087 x hx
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
      exact Set.disjoint_left.mp
        (h_step_50560 0 (Nat.zero_le _) C'' C h_step_9597.1 hC aux_sym_8036) h_step_39100 h_step_52511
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
    intro hi C hC h_step_42087 x hx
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
      exact h_step_36823 (i + 1) hi y
    have hnot := (((D.auxDef_5775 A).aux_iff_lem_1991 i x).mp h_step_26810).1
    have aux_sym_3522 : ((D.auxDef_5775 A).aux_sym_771 i).base x ∈
        ⇑((D.auxDef_5775 A).auxDef_6486 i).base '' C' :=
      AuxNs3914.aux_mem_lem_412 (D.auxDef_5775 A) i C η h_step_36495
        C' aux_sym_600 x ⟨y, h_step_32025, hxy⟩
    obtain ⟨V, hxV, h_step_46993⟩ := (comap_iff_of_scheme_sheaf_lem_9 _ _ _).mp
      (ih (Nat.le_of_succ_le hi) C' h_step_53768 h_step_47070 _ aux_sym_3522)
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

theorem scheme_sheaf_lem_10
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    (C : Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (h_step_42087 : IsClosed
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C))
    (x : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t))
    (hx : x ∈ ⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C) :
    schemeSheafComapDef_15 ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t)
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base '' C, h_step_42087⟩ :
          TopologicalSpace.Closeds
            ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t))) x :=
  scheme_sheaf_le_lem D (auxDef_8286 hres h_step_3470)
    (fun s hs y => of_scheme_lem_187 hres hB h_step_3470 D aux_sym_4595 s hs y)
    (fun s hs h_step_17076 h_step_3381 h₁ h₂ aux_sym_8036 =>
      of_scheme_lem_262 hres hB h_step_3470 D aux_sym_4595 s hs h₁ h₂ aux_sym_8036)
    t ht C hC h_step_42087 x hx

theorem mem_of_scheme_lem_33
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t < (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272)
    (y : ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t))
    (hy : ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base y ∈
      ((((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t).support) :
        Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t))) :
    y ∈ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).iUnionDef_7 t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact aux_sym_9633 := inferInstance
  refine subset_of_scheme_lem_6
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) t ?_ mem_irreducibleComponent
  rw [AuxNs3914.aux_iff_lem_1941]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have h_step_27299 : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have h_step_14274 : irreducibleComponent y ∉
      (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_7070 t := by
    intro hmem
    exact hsub
      (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_iff_lem_1941 t
        (irreducibleComponent y)).1 hmem).2
  have h_step_42087 : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ h_step_27299
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober h_step_27299.1 h_step_42087
  have h_step_13798 : Topology.IsClosedEmbedding
      ⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base :=
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_7417 t
  have h_step_41083 : IsClosed (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
      irreducibleComponent y) := h_step_13798.isClosedMap _ h_step_42087
  have h_step_6223 : IsIrreducible
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
        irreducibleComponent y) := h_step_27299.1.image _ h_step_13798.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ξ)
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
        irreducibleComponent y) :=
    AuxNs6572.aux_lem_7632 h_step_13798 hξ
  have hxi : ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ξ ∉
      ((((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t).support) :
        Set ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t)) :=
    (D.auxDef_5775
      (auxDef_8286 hres h_step_3470)).aux_lem_14645 t
      (irreducibleComponent y) h_step_27299 h_step_14274 ξ hξ
  have h_step_51445 : ∀ x ∈
        (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
          irreducibleComponent y),
      schemeSheafComapDef_15 ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
              irreducibleComponent y, h_step_41083⟩ :
            TopologicalSpace.Closeds
              ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t))) x := by
    intro x hx
    exact scheme_sheaf_lem_10 hres hB h_step_3470 D aux_sym_4595 t (le_of_lt ht)
      (irreducibleComponent y) h_step_27299 h_step_41083 x hx
  have h_step_19983 : (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
        irreducibleComponent y) ⊆
      ((((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t).support) :
        Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t)) := by
    refine subset_of_scheme_sheaf_lem_34 aux_lem_9348 _ _ _ h_step_41083 ?_
    intro x hx
    rw [scheme_sheaf_eq_lem_7]
    exact h_step_51445 x hx
  have hnz : AuxNs6572.AuxNs2963
      ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t) :=
    aux_lem_5704 (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470))
      D.fld_1829 t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_217 t),
      ¬ E ⊆ (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
        irreducibleComponent y) := by
    intro E hE h_step_55409
    exact (AuxNs6572.iff_of_scheme_sheaf_lem _).1 hnz E hE (h_step_55409.trans h_step_19983)
  have hdisj : Disjoint
      (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary t,
        (E.support :
          Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, h_step_52434⟩ := Set.mem_iUnion₂.mp ha
    exact of_scheme_sheaf_lem_313 hres hB h_step_3470 D aux_sym_4595 t (le_of_lt ht) z E hE h_step_52434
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
  have hp : AlgebraicGeometry.Smooth
      (schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) := by
    rw [eq_of_scheme_lem_532]
    exact AuxNs1599.aux_lem_22090
      (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)) t (le_of_lt ht)
  exact of_scheme_sheaf_lem_88
    (schemeDef_92 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470) t) hp
    ((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).ideal t)
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).sheafDef_18 t)
    (⋃ E ∈ (schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).boundary t,
      (E.support :
        Set ↥((schemeDef_185 k Y aux_sym_9633 D (auxDef_8286 hres h_step_3470)).auxDef_136 t)))
    h_step_35614
    (⇑((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ''
      irreducibleComponent y)
    h_step_41083 h_step_6223
    (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base ξ)
    (((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_6486 t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (scheme_sheaf_lem_6 hres hB h_step_3470 D aux_sym_4595 t (le_of_lt ht)
      (irreducibleComponent y) h_step_27299 h_step_41083)
    hcomp hxi hdisj h_step_51445 hy

end AuxNs2584

end AuxNs6572

end
