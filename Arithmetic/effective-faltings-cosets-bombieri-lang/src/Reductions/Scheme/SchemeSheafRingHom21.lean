import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem of_scheme_sheaf_lem_118 (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : AuxNs4589 k p A μ H) :
    AuxNs4589 k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem of_scheme_lem_224 {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem of_scheme_sheaf_lem_250 (k : Type u) [h_step_13350 : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (aux_sym_7635 : AlgebraicGeometry.LocallyOfFiniteType p)
    (aux_sym_4725 : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @AuxNs4589 k h_step_13350 P p aux_sym_7635 A μ H) :
    @AuxNs4589 k h_step_13350 P p' aux_sym_4725 A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem comap_of_scheme_sheaf_lem_9 (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : AuxNs4589 k q A m H) :
    AuxNs4589 k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : sheafDef_2 k (e.hom ≫ q) (A.comap e.hom) m
      = (sheafDef_2 k q A m).comap e.hom := by
    rw [eq_of_sheaf_lem_46, eq_of_sheaf_lem_46]
    exact comap_eq_of_scheme_sheaf_lem_13 k q e.hom (m - 1) A
  rw [iff_of_sheaf_lem_10] at h
  rw [iff_of_sheaf_lem_10]
  intro x
  obtain ⟨U, hU, hxU, h_step_49023⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases h_step_49023 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_5967, aux_sym_2239⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' aux_sym_2398 A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [comap_eq_of_scheme_sheaf_lem_22]
      exact hd
    · rw [comap_of_sheaf_lem_11, htop]
      simp
  · right
    refine ⟨n, AuxNs4495.aux_sym_166 q e c, j, ?_, ?_⟩
    · rw [comap_of_sheaf_lem_11, h_step_5967, AuxNs4495.comap_of_scheme_finset_lem_5]
    · rw [iff_of_sheaf_lem_12] at aux_sym_2239
      rw [iff_of_sheaf_lem_12, AuxNs4495.comap_of_scheme_finset_lem_5, hmax, comap_of_sheaf_lem_11]
      exact Scheme.IdealSheafData.comap_mono _ aux_sym_2239

theorem of_sheaf_lem_21 (h_step_14244 : AuxNs2545.{u})
    (S : AuxNs6492.{u}) (aux_sym_6589 : S.AuxNs91)
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @AuxNs4589 S.base _ S.scheme S.aux_sym_535 aux_sym_6589.fld_2769
      S.ideal S.mult H)
    (u : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.aux_sym_535)] :
    AuxNs4589 S.base (u.proj t ≫ S.aux_sym_535) (u.ideal t) S.mult
      (AuxNs2495.sheafComapDef_15 u H t) := by
  have h_step_54781 : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.aux_sym_535) := by
    intro i hi
    have aux_sym_4595 : AlgebraicGeometry.Smooth (u.auxDef_2183.schemeDef_142 i) :=
      AuxNs4161.aux_lem_15163 aux_lem_22218 aux_sym_6589 u.auxDef_2183 i
        (by rw [AuxNs3839.aux_eq_lem_10399]; exact hi)
    rw [AuxNs3839.aux_eq_lem_1919] at aux_sym_4595
    exact of_scheme_lem_224 aux_sym_4595
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.aux_sym_535),
        @AuxNs4589 S.base _ _ (u.proj i ≫ S.aux_sym_535) inst
          (u.ideal i) S.mult (AuxNs2495.sheafComapDef_15 u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.aux_sym_535) := by
          rw [← u.proj_zero]
          exact inst
        refine of_scheme_sheaf_lem_250 S.base hiso inst ?_ (u.aux_sym_3230).symm
          (AuxNs2495.comap_eq_of_sheaf_lem_21 u H).symm
          (@comap_of_scheme_sheaf_lem_9 S.base _ _ _ S.aux_sym_535 aux_sym_6589.smooth
            aux_sym_6589.fld_2769 u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have h_step_8877 : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.aux_sym_535) :=
          h_step_54781 j (le_of_lt hjl)
        have h_step_21888 : AlgebraicGeometry.LocallyOfFiniteType (u.auxDef_2183.schemeDef_142 j) := by
          rw [AuxNs3839.aux_eq_lem_1919]
          exact h_step_8877
        have h_step_49948 : AlgebraicGeometry.LocallyOfFiniteType
            (u.auxDef_2183.schemeDef_142 (j + 1)) := by
          rw [AuxNs3839.aux_eq_lem_1919]
          exact inst
        have hlt : j < u.auxDef_2183.toAuxStruct71.length := by
          rw [AuxNs3839.aux_eq_lem_10399]
          exact hjl
        have hadm := of_scheme_sheaf_lem_250 S.base h_step_8877 h_step_21888
          (AuxNs3839.aux_eq_lem_1919 u j).symm
          (AuxNs3839.aux_eq_lem_8688 u j).symm
          (rfl : AuxNs2495.sheafComapDef_15 u H j = AuxNs2495.sheafComapDef_15 u H j)
          (ih (le_of_lt hjl) h_step_8877)
        have aux_sym_5024 := @AuxNs2545.of_sheaf_lem_34 h_step_14244 S aux_sym_6589 h_step_26621 u.auxDef_2183
          j hlt h_step_21888 h_step_49948 (AuxNs2495.sheafComapDef_15 u H j) hadm
        have h_step_51771 : schemeSheafDef_9 (u.auxDef_2183.aux_sym_1013 j) (u.auxDef_2183.center j)
            (AuxNs2495.sheafComapDef_15 u H j) = AuxNs2495.sheafComapDef_15 u H (j + 1) := by
          simp only [AuxNs3839.aux_eq_lem_12104, AuxNs3839.aux_eq_lem_8556,
            AuxNs2495.of_sheaf_lem_24]
          rfl
        exact of_scheme_sheaf_lem_250 S.base h_step_49948 inst
          (AuxNs3839.aux_eq_lem_1919 u (j + 1))
          (AuxNs3839.aux_eq_lem_8688 u (j + 1)) h_step_51771 aux_sym_5024
  exact key t ht (h_step_54781 t ht)

private theorem le_of_scheme_sheaf_lem_93 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h_step_23599 : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := h_step_23599
  have aux_sym_5181 : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq aux_sym_5181.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq aux_sym_5181)

theorem of_sheaf_lem_16 (h_step_14244 : AuxNs2545.{u})
    (S : AuxNs6492.{u}) (aux_sym_6589 : S.AuxNs91)
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @AuxNs4589 S.base _ S.scheme S.aux_sym_535 aux_sym_6589.fld_2769
      S.ideal S.mult H)
    (u : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (h0 : AuxNs918 (u.proj 0 ≫ S.aux_sym_535) [AuxNs2495.sheafComapDef_15 u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    AuxNs918 (u.proj t ≫ S.aux_sym_535)
      (AuxNs2495.sheafComapDef_15 u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.aux_sym_535) := by
    intro i hi
    have aux_sym_4595 : AlgebraicGeometry.Smooth (u.auxDef_2183.schemeDef_142 i) :=
      AuxNs4161.aux_lem_15163 aux_lem_22218 aux_sym_6589 u.auxDef_2183 i
        (by rw [AuxNs3839.aux_eq_lem_10399]; exact hi)
    rw [AuxNs3839.aux_eq_lem_1919] at aux_sym_4595
    exact aux_sym_4595
  have h_step_2030 : ∀ i : ℕ, i < u.length →
      AuxNs2495.sheafComapDef_15 u H i ≤ u.center i := by
    intro i hi
    have h_step_53172 : AlgebraicGeometry.Smooth (u.proj i ≫ S.aux_sym_535) := hsmooth i (le_of_lt hi)
    have h_step_22794 : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.aux_sym_535) :=
      of_scheme_lem_224 h_step_53172
    have hcz : CharZero S.base := aux_sym_6589.charZero
    have hadm := of_sheaf_lem_21 h_step_14244 S aux_sym_6589 h_step_26621 H hH u i (le_of_lt hi)
    have hcos := hadm.subset_of_sheaf_lem aux_sym_6589.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((AuxNs2495.sheafComapDef_15 u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.fld_1330 i hi) hcos
    have h_step_54710 : (u.center i).support ≤ (AuxNs2495.sheafComapDef_15 u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : AuxNs2495.sheafComapDef_15 u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp h_step_54710
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have h_step_37961 : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.aux_sym_535)) := u.aux_sym_4760 i hi
    have h_step_23599 : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      of_scheme_lem_123 ((u.center i).subschemeι ≫ (u.proj i ≫ S.aux_sym_535))
    exact le_trans h1 (le_of_scheme_sheaf_lem_93 (u.center i) h_step_23599)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have h_step_3397 : j ≤ u.length := le_of_lt hjl
      have h_step_52321 : AlgebraicGeometry.Smooth (u.proj j ≫ S.aux_sym_535) := hsmooth j h_step_3397
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.aux_sym_535) :=
        of_scheme_lem_224 h_step_52321
      have h_step_16721 : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        AuxNs4161.aux_lem_2317 aux_lem_22218 aux_sym_6589 u.auxDef_2183 (j + 1)
          (by rw [AuxNs3839.aux_eq_lem_10399]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have h_step_22331 : AuxNs918 (u.proj j ≫ S.aux_sym_535)
          (AuxNs2495.sheafComapDef_15 u H j :: (u.boundary j).drop S.boundary.length) := ih h_step_3397
      have h_step_45072 : AuxNs3933 (u.proj j ≫ S.aux_sym_535) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have h_step_27684 := u.aux_sym_2162 j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at h_step_27684
        exact AuxNs3933.of_sheaf_list_lem_42 h_step_27684
      have hcons : AuxNs3933 (u.proj j ≫ S.aux_sym_535) (u.center j)
          (AuxNs2495.sheafComapDef_15 u H j :: (u.boundary j).drop S.boundary.length) := by
        have h_step_27032 : AlgebraicGeometry.Smooth (u.auxDef_2183.schemeDef_142 j) := by
          rw [AuxNs3839.aux_eq_lem_1919]
          exact h_step_52321
        have hlt : j < u.auxDef_2183.toAuxStruct71.length := by
          rw [AuxNs3839.aux_eq_lem_10399]
          exact hjl
        have h_step_787 : AuxNs918 (u.auxDef_2183.schemeDef_142 j)
            (AuxNs2495.sheafComapDef_15 u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [AuxNs3839.aux_eq_lem_1919]
          exact h_step_22331
        have h_step_19317 : AuxNs3933 (u.auxDef_2183.schemeDef_142 j) (u.auxDef_2183.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [AuxNs3839.aux_eq_lem_1919, AuxNs3839.aux_eq_lem_8556]
          exact h_step_45072
        have h_step_15220 : AuxNs2495.sheafComapDef_15 u H j ≤ u.auxDef_2183.center j := by
          rw [AuxNs3839.aux_eq_lem_8556]
          exact h_step_2030 j hjl
        have hres := @AuxNs2545.of_sheaf_list_lem_38 h_step_14244 S u.auxDef_2183 j hlt h_step_27032
          (AuxNs2495.sheafComapDef_15 u H j) ((u.boundary j).drop S.boundary.length)
          h_step_787 h_step_19317 h_step_15220
        rw [AuxNs3839.aux_eq_lem_1919, AuxNs3839.aux_eq_lem_8556] at hres
        exact hres
      have aux_sym_7917 : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (schemeSheafDef_9 (u.map j) (u.center j)) ++
            [schemeSheafComapDef_21 (u.map j) (u.center j)] :=
        u.aux_lem_4124 hjl S.boundary.length
          (by rw [u.aux_eq_lem_52 j h_step_3397]; omega)
      rw [aux_sym_7917, AuxNs2495.of_sheaf_lem_24, u.aux_sym_4439 j, Category.assoc]
      exact of_scheme_sheaf_lem_159 (u.proj j ≫ S.aux_sym_535) (u.map j)
        (u.center j) (AuxNs2495.sheafComapDef_15 u H j)
        ((u.boundary j).drop S.boundary.length) (u.fld_1324 j hjl) h_step_22331 hcons

end AuxNs6572

end
