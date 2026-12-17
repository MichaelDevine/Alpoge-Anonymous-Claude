import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeContinuousIUnionMem
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafSubmoduleEq8
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem eq_of_scheme_sheaf_lem_375 {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem mem_of_scheme_sheaf_lem_24 {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem scheme_sheaf_eq_lem_19 {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [eq_of_scheme_sheaf_lem_375, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have h_step_55020 : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [h_step_55020 y]; exact hy)⟩
  have h_step_36076 : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [h_step_36076]; exact isClosed_univ)
  have aux_sym_5181 : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, h_step_36076, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr aux_sym_5181
  exact ⟨asIso ψ, hψ⟩

theorem eq_of_scheme_lem_414 {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have h_step_26 : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := scheme_sheaf_eq_lem_19 f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := scheme_sheaf_eq_lem_19 g (Scheme.Hom.ker f).support hB
    (by rw [← h_step_26, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem le_of_scheme_lem_72 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] :
    ∀ i ≤ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272,
      AlgebraicGeometry.IsNoetherian ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i) := by
  intro i hi
  have h := AuxNs3914.aux_lem_28306
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 i hi
  rw [AuxNs2614.aux_eq_lem_7829] at h
  exact h

private theorem aux_lem_28032 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (iff_of_sheaf_lem_5 I x).mp
    (subset_of_sheaf_lem_3 h 1 ((iff_of_sheaf_lem_5 J x).mpr hx))

private theorem iff_of_scheme_sheaf_lem_22 {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem comap_of_sheaf_lem_21 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [comap_eq_of_scheme_sheaf_lem_187] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [comap_eq_of_scheme_sheaf_lem_187]
      exact hx
    exact h

private theorem list_i_union_mem_lem {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro aux_sym_446 hsub
      have h_step_6494 : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have h_step_21786 : IsClosed (g a) := aux_sym_446 a (List.mem_cons.mpr (Or.inl rfl))
      have h_step_14618 : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => aux_sym_446 t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ h_step_21786 h_step_14618 h_step_6494 with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, aux_sym_1270⟩ := ih (fun t ht => aux_sym_446 t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), aux_sym_1270⟩

private theorem of_scheme_sheaf_lem_64 {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (schemeSheafComapDef_3 π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (schemeSheafComapDef_3 π Z J) := by
    rw [comap_of_scheme_sheaf_lem_108]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((schemeSheafComapDef_3 π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem mem_of_scheme_sheaf_lem_15 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (schemeSheafComapDef_3 π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (schemeSheafDef_9 π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [eq_of_scheme_sheaf_lem_375]
    exact (comap_of_sheaf_lem_21 π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (comap_of_sheaf_lem_21 π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ schemeSheafComapDef_7 π Z J := by
    rw [comap_of_scheme_sheaf_lem_27]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(schemeSheafComapDef_7 π Z J).ι.base := by
    have h_step_41883 : Set.range ⇑(schemeSheafComapDef_7 π Z J).ι.base
        = ((schemeSheafComapDef_7 π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (schemeSheafComapDef_7 π Z J).range_ι
    rw [h_step_41883]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(schemeSheafComapDef_3 π Z J).base y' = x := by
    rw [comap_of_scheme_sheaf_lem_108]
    show ⇑(J.comap π).subschemeι.base (⇑(schemeSheafComapDef_7 π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((schemeSheafDef_9 π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [eq_of_scheme_sheaf_lem_95, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def schemeSheafDef_42 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (j : ℕ) :
    (S.aux_sym_217 j).IdealSheafData :=
  S.schemeSheafListDef_5.ideal j

private theorem comap_eq_of_scheme_lem_3 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (j : ℕ)
    (hj : j < S.aux_sym_272) :
    schemeSheafComapDef_21 (S.aux_sym_771 j) (S.sheafDef_18 j) * schemeSheafDef_42 S (j + 1)
      = (schemeSheafDef_42 S j).comap (S.aux_sym_771 j) :=
  S.schemeSheafListDef_5.fld_2193 j hj

private theorem le_of_scheme_lem_62 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (j : ℕ)
    (hj : j < S.aux_sym_272) : schemeSheafDef_42 S j ≤ S.sheafDef_18 j :=
  (iff_of_scheme_sheaf_lem_14 _ _).mp (S.schemeSheafListDef_5.fld_1781 j hj)

private theorem aux_lem_24678 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (j : ℕ)
    (hj : j < S.aux_sym_272) :
    S.auxDef_20 (j + 1)
      = List.map (schemeSheafDef_9 (S.aux_sym_771 j) (S.sheafDef_18 j)) (S.auxDef_20 j)
        ++ [schemeSheafComapDef_21 (S.aux_sym_771 j) (S.sheafDef_18 j)] :=
  S.schemeSheafListDef_5.fld_44 j hj

private theorem iff_of_scheme_lem_20 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (j : ℕ)
    (x : ↥(S.aux_sym_217 j)) :
    x ∈ Set.range ⇑(S.auxDef_6486 j).base ↔ x ∈ (S.schemeSheafDef_64 j).support := by
  have h : Set.range ⇑(S.auxDef_6486 j).base
      = (((S.schemeSheafDef_64 j).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 j))
          : Set ↥(S.aux_sym_217 j)) := by
    rw [S.aux_eq_lem_14329 j]
    exact eq_of_scheme_sheaf_lem_375 _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.auxDef_6486 j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.schemeSheafDef_64 j).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 j))
        : Set ↥(S.aux_sym_217 j)) := hx
    rw [← h] at h2
    exact h2

private theorem le_of_scheme_lem_5 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633)
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (hbase : ∀ x : ↥(S.aux_sym_217 0), x ∈ (schemeSheafDef_42 S 0).support →
      x ∈ Set.range ⇑(S.auxDef_6486 0).base) :
    ∀ j ≤ S.aux_sym_272, ∀ x : ↥(S.aux_sym_217 j), x ∈ (schemeSheafDef_42 S j).support →
      x ∈ Set.range ⇑(S.auxDef_6486 j).base ∨ ∃ E ∈ S.auxDef_20 j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have h_step_19727 : j < S.aux_sym_272 := hj
      have h_step_38299 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (j + 1)) := hN (j + 1) hj
      have h_step_15356 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (j + 1)) := inferInstance
      have hxp : x ∈ (schemeSheafComapDef_21 (S.aux_sym_771 j) (S.sheafDef_18 j)
          * schemeSheafDef_42 S (j + 1)).support :=
        (iff_of_scheme_sheaf_lem_22 (schemeSheafComapDef_21 (S.aux_sym_771 j) (S.sheafDef_18 j))
          (schemeSheafDef_42 S (j + 1)) x).mpr (Or.inr hx)
      rw [comap_eq_of_scheme_lem_3 S j h_step_19727] at hxp
      have hx1 : ⇑(S.aux_sym_771 j).base x ∈ (schemeSheafDef_42 S j).support :=
        (comap_of_sheaf_lem_21 (S.aux_sym_771 j) (schemeSheafDef_42 S j) x).mp hxp
      by_cases h_step_36500 : x ∈ (schemeSheafComapDef_21 (S.aux_sym_771 j) (S.sheafDef_18 j)).support
      · have h_step_35617 : schemeSheafComapDef_21 (S.aux_sym_771 j) (S.sheafDef_18 j) ∈ S.auxDef_20 (j + 1) := by
          rw [aux_lem_24678 S j h_step_19727]
          simp
        exact Or.inr ⟨_, h_step_35617, h_step_36500⟩
      · have hnc : ⇑(S.aux_sym_771 j).base x ∉ (S.sheafDef_18 j).support := by
          intro hc
          apply h_step_36500
          have aux_sym_10106 : x ∈ ((S.sheafDef_18 j).comap (S.aux_sym_771 j)).support :=
            (comap_of_sheaf_lem_21 (S.aux_sym_771 j) (S.sheafDef_18 j) x).mpr hc
          rw [comap_eq_of_scheme_sheaf_lem_77]
          exact aux_sym_10106
        rcases ih (le_of_lt h_step_19727) (⇑(S.aux_sym_771 j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.aux_sym_771 j).base x ∈ (S.schemeSheafDef_64 j).support :=
            (iff_of_scheme_lem_20 S j _).mp hA
          have h2 := mem_of_scheme_sheaf_lem_15 (S.aux_sym_771 j) (S.sheafDef_18 j)
            (S.schemeSheafDef_64 j)
            (of_scheme_sheaf_lem_64 (S.aux_sym_771 j) (S.sheafDef_18 j)
              (S.schemeSheafDef_64 j)) x h1 hnc
          refine (iff_of_scheme_lem_20 S (j + 1) x).mpr ?_
          rw [S.aux_lem_19875 j]
          exact h2
        · have h_step_35617 : schemeSheafDef_9 (S.aux_sym_771 j) (S.sheafDef_18 j) E
              ∈ S.auxDef_20 (j + 1) := by
            rw [aux_lem_24678 S j h_step_19727]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have h_step_8116 := mem_of_scheme_sheaf_lem_15 (S.aux_sym_771 j) (S.sheafDef_18 j) E
            (of_scheme_sheaf_lem_64 (S.aux_sym_771 j) (S.sheafDef_18 j) E) x hxE hnc
          exact Or.inr ⟨_, h_step_35617, h_step_8116⟩

private theorem of_scheme_lem_447 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633)
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (hsupp : ∀ j ≤ S.aux_sym_272, ∀ x : ↥(S.aux_sym_217 j), x ∈ (schemeSheafDef_42 S j).support →
      x ∈ Set.range ⇑(S.auxDef_6486 j).base ∨ ∃ E ∈ S.auxDef_20 j, x ∈ E.support)
    (aux_sym_1068 : ∀ j ≤ S.aux_sym_272, ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 j), ∀ E ∈ S.auxDef_20 j,
      ¬ (⇑(S.auxDef_6486 j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 j)) : Set ↥(S.aux_sym_217 j)))) :
    S.auxDef_11966 := by
  intro i hi
  have h_step_25440 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i) := hN i hi.le
  have h_step_53605 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 i) := inferInstance
  have h_step_35558 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) :=
    S.aux_lem_21143 i h_step_53605
  have h_step_4815 : AlgebraicGeometry.Smooth
      ((S.sheafDef_18 i).subschemeι ≫ S.schemeDef_20 i) := S.schemeSheafListDef_5.aux_lem_5117 i hi
  have h_step_1944 : AlgebraicGeometry.IsReduced (S.sheafDef_18 i).subscheme :=
    of_scheme_lem_304 ((S.sheafDef_18 i).subschemeι ≫ S.schemeDef_20 i) h_step_4815
  have h_step_27826 : TopologicalSpace.NoetherianSpace ↥(S.sheafDef_18 i).subscheme := inferInstance
  have h_step_9657 : Set.range ⇑(S.auxDef_6486 i).base
      = (((S.schemeSheafDef_64 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i))
          : Set ↥(S.aux_sym_217 i)) := by
    rw [S.aux_eq_lem_14329 i]
    exact eq_of_scheme_sheaf_lem_375 _
  have h_step_14669 : Set.range ⇑((S.sheafDef_18 i).subschemeι).base
      = (((S.sheafDef_18 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i))
          : Set ↥(S.aux_sym_217 i)) :=
    eq_of_scheme_sheaf_lem_375 _
  have hdom : ∀ x : ↥(S.sheafDef_18 i).subscheme,
      IsDomain (((S.sheafDef_18 i).subscheme).presheaf.stalk x) := fun x =>
    of_scheme_lem_366 ((S.sheafDef_18 i).subschemeι ≫ S.schemeDef_20 i) h_step_4815 x
  have h_step_16799 : ⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i
      ⊆ Set.range ⇑((S.sheafDef_18 i).subschemeι).base := by
    rw [h_step_14669]
    exact S.aux_subset_lem_91 i
  have h_step_47336 : IsClosed (Set.range ⇑(S.auxDef_6486 i).base ∪
      ⋃ E ∈ S.auxDef_20 i,
        ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i))) := by
    refine IsClosed.union ?_ ?_
    · rw [h_step_9657]
      exact ((S.schemeSheafDef_64 i).support).2
    · exact Set.Finite.isClosed_biUnion (S.auxDef_20 i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.auxDef_7070 i,
      ⇑((S.sheafDef_18 i).subschemeι).base ⁻¹' (⇑(S.auxDef_6486 i).base '' C)
        ∈ irreducibleComponents ↥(S.sheafDef_18 i).subscheme := by
    intro C hC
    obtain ⟨h_step_54506, h_step_30178⟩ := (S.aux_iff_lem_1941 i C).mp hC
    have h_step_5657 : IsIrreducible (⇑(S.auxDef_6486 i).base '' C) :=
      h_step_54506.1.image _ ((S.auxDef_6486 i).continuous).continuousOn
    have h_step_51987 : ⇑(S.auxDef_6486 i).base '' C
        ⊆ Set.range ⇑((S.sheafDef_18 i).subschemeι).base := by
      rw [h_step_14669]
      exact h_step_30178
    refine ⟨aux_lem_15791
      ((S.sheafDef_18 i).subschemeι.isEmbedding) h_step_5657 h_step_51987, ?_⟩
    intro s hs hKs
    have h_step_53942 : ⇑((S.sheafDef_18 i).subschemeι).base ''
        (⇑((S.sheafDef_18 i).subschemeι).base ⁻¹' (⇑(S.auxDef_6486 i).base '' C))
        = ⇑(S.auxDef_6486 i).base '' C := Set.image_preimage_eq_of_subset h_step_51987
    have h_step_48329 : IsIrreducible (closure (⇑((S.sheafDef_18 i).subschemeι).base '' s)) :=
      (hs.image _ (((S.sheafDef_18 i).subschemeι).continuous).continuousOn).closure
    have h_step_9747 : ⇑(S.auxDef_6486 i).base '' C
        ⊆ closure (⇑((S.sheafDef_18 i).subschemeι).base '' s) := by
      rw [← h_step_53942]
      exact (Set.image_mono hKs).trans subset_closure
    have h_step_9138 : ⇑((S.sheafDef_18 i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.auxDef_6486 i).base ∪
          ⋃ E ∈ S.auxDef_20 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.sheafDef_18 i).subschemeι).base w ∈ (S.sheafDef_18 i).support := by
        have h0 : ⇑((S.sheafDef_18 i).subschemeι).base w
            ∈ (((S.sheafDef_18 i).support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i))
                : Set ↥(S.aux_sym_217 i)) := by
          rw [← h_step_14669]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.sheafDef_18 i).subschemeι).base w ∈ (schemeSheafDef_42 S i).support :=
        aux_lem_28032 (le_of_scheme_lem_62 S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have h_step_9772 : closure (⇑((S.sheafDef_18 i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.auxDef_6486 i).base ∪
          ⋃ E ∈ S.auxDef_20 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i)) :=
      (IsClosed.closure_subset_iff h_step_47336).mpr h_step_9138
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp h_step_48329.2 _ _
        (by rw [h_step_9657]; exact ((S.schemeSheafDef_64 i).support).2)
        (Set.Finite.isClosed_biUnion (S.auxDef_20 i).finite_toSet (fun E _ => (E.support).2))
        h_step_9772 with h_step_49023 | h_step_49023
    · have hG := h_step_54506.2
        (aux_lem_15791 ((S.auxDef_6486 i).isEmbedding) h_step_48329 h_step_49023)
        (fun z hz => h_step_9747 (Set.mem_image_of_mem _ hz))
      have h_step_45528 : closure (⇑((S.sheafDef_18 i).subschemeι).base '' s)
          ⊆ ⇑(S.auxDef_6486 i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset h_step_49023]
        exact Set.image_mono hG
      intro z hz
      exact h_step_45528 (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := list_i_union_mem_lem h_step_48329
        (fun E : (S.aux_sym_217 i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i)))
        (S.auxDef_20 i) (fun E _ => (E.support).2) h_step_49023
      exact ((aux_sym_1068 i hi.le C h_step_54506 E hE) (h_step_9747.trans hFE)).elim
  have h_step_35613 : ⇑((S.sheafDef_18 i).subschemeι).base ⁻¹'
      (⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i)
      = ⋃₀ ((fun C : Set ↥(S.schemeDef_270 i) =>
          ⇑((S.sheafDef_18 i).subschemeι).base ⁻¹' (⇑(S.auxDef_6486 i).base '' C))
            '' S.auxDef_7070 i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.i_union_eq_lem_14 i] at hw
      obtain ⟨C, hC, h_step_52511⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, h_step_52511, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, h_step_52511, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.i_union_eq_lem_14 i]
      exact ⟨C, hC, h_step_52511⟩
  have h_step_14775 : IsOpen (⇑((S.sheafDef_18 i).subschemeι).base ⁻¹'
      (⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i)) := by
    rw [h_step_35613]
    refine i_union_lem_11 _ ?_
    · intro aux_sym_4529 h_step_44884 W hW h_step_45762
      obtain ⟨C, hC, rfl⟩ := h_step_44884
      rw [Set.disjoint_left]
      intro z aux_sym_10234 hz2
      have h_step_4150 := eq_of_scheme_lem_489 _ hdom (hcomp C hC) hW aux_sym_10234 hz2
      refine h_step_45762 ?_
      rw [← h_step_4150]
      exact ⟨C, hC, rfl⟩
  have h_step_40430 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base := by
    refine ⟨(S.auxDef_6486 i).isEmbedding, ?_⟩
    rw [h_step_9657]
    exact ((S.schemeSheafDef_64 i).support).2
  have h_step_821 : IsClosed (⇑((S.sheafDef_18 i).subschemeι).base ⁻¹'
      (⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i)) :=
    (h_step_40430.isClosedMap _ (S.aux_lem_21719 i)).preimage
      ((S.sheafDef_18 i).subschemeι).continuous
  obtain ⟨U, h_step_41278⟩ : ∃ U : ((S.sheafDef_18 i).subscheme).Opens,
      (U : Set ↥(S.sheafDef_18 i).subscheme)
        = ⇑((S.sheafDef_18 i).subschemeι).base ⁻¹'
          (⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i) :=
    ⟨⟨_, h_step_14775⟩, rfl⟩
  have h_step_14618 : IsClosed ((U : Set ↥(S.sheafDef_18 i).subscheme)) := by
    rw [h_step_41278]
    exact h_step_821
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.of_scheme_lem_499 U h_step_14618
  have : AlgebraicGeometry.IsReduced (S.schemeSheafDef_60 i).subscheme := by
    rw [S.scheme_sheaf_eq_lem_20 i]
    exact Scheme.IdealSheafData.scheme_sheaf_lem_2 _ _
  have h_step_39402 : Set.range ⇑(S.auxDef_10336 i).base = S.iUnionDef_7 i := by
    have h1 : Set.range ⇑(S.auxDef_10336 i).base
        = (((S.schemeSheafDef_60 i).support : TopologicalSpace.Closeds ↥(S.schemeDef_270 i))
            : Set ↥(S.schemeDef_270 i)) := eq_of_scheme_sheaf_lem_375 _
    rw [h1, S.scheme_sheaf_eq_lem_20 i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.aux_eq_lem_3259 i]
  have hrf : Set.range ⇑(S.auxDef_10336 i ≫ S.auxDef_6486 i).base
      = ⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i := by
    rw [Scheme.Hom.eq_of_scheme_lem_371, h_step_39402]
  have h_step_11437 : Set.range ⇑U.ι.base = (U : Set ↥(S.sheafDef_18 i).subscheme) := U.range_ι
  have h_step_47391 : Set.range ⇑(U.ι ≫ (S.sheafDef_18 i).subschemeι).base
      = ⇑(S.auxDef_6486 i).base '' S.iUnionDef_7 i := by
    rw [Scheme.Hom.eq_of_scheme_lem_371, h_step_11437, h_step_41278]
    exact Set.image_preimage_eq_of_subset h_step_16799
  obtain ⟨e, he⟩ := eq_of_scheme_lem_414 (S.auxDef_10336 i ≫ S.auxDef_6486 i)
    (U.ι ≫ (S.sheafDef_18 i).subschemeι) (hrf.trans h_step_47391.symm)
  exact ⟨U, h_step_14618, e, he⟩

private theorem of_scheme_lem_410 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] :
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_11966 := by
  have hN := le_of_scheme_lem_72 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633
  have h_step_21166 :
      IsClosed (Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 0).base) := by
    rw [(AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_eq_lem_14329 0, eq_of_scheme_sheaf_lem_375]
    exact (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafDef_64 0).support).2
  have heq : schemeSheafDef_42 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 0).base, h_step_21166⟩ :
          TopologicalSpace.Closeds ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 0)) :=
    AuxNs2584.scheme_sheaf_lem_16
      (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A h_step_21166
  have hbase : ∀ x : ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 0),
      x ∈ (schemeSheafDef_42 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) 0).support →
        x ∈ Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 0).base := by
    intro x hx
    rw [heq] at hx
    exact mem_of_scheme_sheaf_lem_24 _ x hx
  refine of_scheme_lem_447 _ hN (le_of_scheme_lem_5 _ hN hbase) ?_
  intro j hj C hC E hE
  exact AuxNs2584.subset_of_sheaf_lem_7
    (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A j hj C hC E hE

theorem aux_lem_29809 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_141 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ i hi
  obtain ⟨T, h_step_19373, e, he⟩ := of_scheme_lem_410 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i hi
  have h_step_23278 : AlgebraicGeometry.Smooth
      (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafDef_18 i).subschemeι
        ≫ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_20 i) :=
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafListDef_5.aux_lem_5117 i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.of_scheme_lem_499 T h_step_19373
  have key := congrArg
    (fun m => m ≫ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_20 i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem aux_lem_8267 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_89 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact of_scheme_lem_410 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633

end AuxNs6572

end
