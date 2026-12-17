import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafSubmoduleEq8
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafListEq25
import Reductions.Scheme.SchemeSheafContinuousNonempty
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeSheafComap2
import Reductions.Scheme.SchemeContinuousIUnion
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_399 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem scheme_lem_49 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace AuxNs2614

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  (S : AuxNs2614 k Y aux_sym_9633)

private theorem scheme_mem_lem_3 {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← eq_of_scheme_lem_399, hfac]⟩

theorem aux_mem_lem_479 (i : ℕ) (p : ↥(S.schemeDef_270 i))
    (hp : p ∈ ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)))
    (hmem : (S.auxDef_6486 i).base p ∈ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) :
    p ∈ (((S.schemeSheafComapDef_16 i).support : TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) :
      Set ↥(S.schemeDef_270 i)) := by
  have hU : p ∈ S.auxDef_12812 i := hp
  have htrace : p ∈ ((S.sheafComapDef_4 i).support : Set ↥(S.schemeDef_270 i)) := by
    rw [S.comap_eq_lem_53 i]
    exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hmem
  have aux_sym_2439 : (⟨p, hU⟩ : ↥(S.auxDef_12812 i)) ∈
      ((((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).support :
        TopologicalSpace.Closeds ↥(S.auxDef_12812 i).toScheme) :
        Set ↥(S.auxDef_12812 i).toScheme) :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at aux_sym_2439
  obtain ⟨q, hq⟩ := aux_sym_2439
  have h_step_7688 := scheme_mem_lem_3
    (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫ (S.auxDef_12812 i).ι) q
  rw [eq_of_scheme_lem_399, hq] at h_step_7688
  rw [S.scheme_comap_lem i]
  exact h_step_7688

private theorem aux_le_lem_5671
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (hopen : ∀ j < S.aux_sym_272, IsOpen (S.iUnionDef_7 j))
    (h_step_53513 : S.auxDef_3005) :
    ∀ (i : ℕ), i ≤ S.aux_sym_272 → ∀ p : ↥(S.schemeDef_270 i),
      ¬ S.auxDef_5775.auxDef_132 i ((S.auxDef_6486 i).base p) →
      (S.auxDef_5199 i ≫ S.auxDef_5448).base p ∈
        ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_step_13391 : ∀ m, m ≤ S.aux_sym_272 → TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.auxDef_5775.aux_lem_9804 _) hp
  | succ j ih =>
      intro hj p hp
      have h_step_19727 : j < S.aux_sym_272 := Nat.lt_of_succ_le hj
      have h_step_3397 : j ≤ S.aux_sym_272 := Nat.le_of_lt h_step_19727
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 j) := h_step_13391 j h_step_3397
      have h_step_55367 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 j) :=
        S.aux_lem_2318 j
      have h_step_30066 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (j + 1)) := h_step_13391 (j + 1) hj
      have key : (S.auxDef_6486 j).base ((S.auxDef_9120 j).base p)
          = (S.aux_sym_771 j).base ((S.auxDef_6486 (j + 1)).base p) := by
        have h : (S.auxDef_9120 j ≫ S.auxDef_6486 j).base p
            = (S.auxDef_6486 (j + 1) ≫ S.aux_sym_771 j).base p := by
          rw [S.aux_eq_lem_12530 j]
        simpa using h
      have h_step_7145 : (S.auxDef_5199 (j + 1) ≫ S.auxDef_5448).base p
          = (S.auxDef_5199 j ≫ S.auxDef_5448).base ((S.auxDef_9120 j).base p) := by
        simp
      rw [h_step_7145]
      by_cases hc : (S.aux_sym_771 j).base ((S.auxDef_6486 (j + 1)).base p) ∈
          ((S.sheafDef_18 j).support : Set ↥(S.aux_sym_217 j))
      · have hfc : (S.auxDef_9120 j).base p ∈
            ((S.auxDef_12812 j : (S.schemeDef_270 j).Opens) : Set ↥(S.schemeDef_270 j)) :=
          S.aux_subset_lem_62 j h_step_19727 h_step_55367 h_step_30066 (hopen j h_step_19727) ⟨p, rfl⟩
        have hmem : (S.auxDef_6486 j).base ((S.auxDef_9120 j).base p) ∈
            ((S.sheafDef_18 j).support : Set ↥(S.aux_sym_217 j)) := by
          rw [key]
          exact hc
        exact h_step_53513 j h_step_19727 ((S.auxDef_9120 j).base p)
          (S.aux_mem_lem_479 j ((S.auxDef_9120 j).base p)
            hfc hmem)
      · refine ih h_step_3397 ((S.auxDef_9120 j).base p) ?_
        intro aux_sym_446
        have h_step_42591 : S.auxDef_5775.auxDef_132 j ((S.aux_sym_771 j).base ((S.auxDef_6486 (j + 1)).base p)) := by
          rw [← key]
          exact aux_sym_446
        exact hp ((S.auxDef_5775.aux_iff_lem_1991 j ((S.auxDef_6486 (j + 1)).base p)).mpr ⟨hc, h_step_42591⟩)

theorem aux_mem_lem_2381 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (hopen : ∀ j < S.aux_sym_272, IsOpen (S.iUnionDef_7 j))
    (h_step_53513 : S.auxDef_3005)
    (i : ℕ) (hi : i ≤ S.aux_sym_272) (p : ↥(S.schemeDef_270 i))
    (hp : ¬ S.auxDef_5775.auxDef_132 i ((S.auxDef_6486 i).base p)) :
    (S.auxDef_5199 i ≫ S.auxDef_5448).base p ∈
      ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  aux_le_lem_5671 S hN hopen h_step_53513 i hi p hp

private theorem mem_of_scheme_sheaf_lem_15 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (aux_sym_5944 : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((AuxNs6572.schemeSheafDef_9 π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [AuxNs6572.of_scheme_sheaf_lem_252 π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD aux_sym_5944))

private theorem aux_le_lem_10116
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) :
    ∀ (i : ℕ), i ≤ S.schemeSheafListDef_5.length → ∀ x : ↥(S.schemeSheafListDef_5.auxDef_136 i),
      (∀ E ∈ S.schemeSheafListDef_5.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.schemeSheafListDef_5.auxDef_136 i)) :
          Set ↥(S.schemeSheafListDef_5.auxDef_136 i))) →
      S.auxDef_5775.auxDef_132 i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.auxDef_5775.aux_lem_9804 x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.schemeSheafListDef_5.length := hi
      have h_step_9040 := S.schemeSheafListDef_5.aux_lem_24678 i hilt
      have h_step_36500 : S.schemeSheafListDef_5.aux_decl_737 i ∈ S.schemeSheafListDef_5.boundary (i + 1) := by
        rw [h_step_9040]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.schemeSheafListDef_5.aux_sym_1013 i).base x) ∉
          (((S.schemeSheafListDef_5.center i).support :
            TopologicalSpace.Closeds ↥(S.schemeSheafListDef_5.auxDef_136 i)) : Set ↥(S.schemeSheafListDef_5.auxDef_136 i)) := by
        intro hmem
        refine hx _ h_step_36500 ?_
        rw [S.schemeSheafListDef_5.comap_eq_lem_22 i]
        exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hmem
      refine (S.auxDef_5775.aux_iff_lem_1991 i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.schemeSheafListDef_5.aux_sym_1013 i).base x) ?_
      intro E hE hmem
      have h_step_48183 : AlgebraicGeometry.IsLocallyNoetherian (S.schemeSheafListDef_5.auxDef_136 (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (AuxNs6572.schemeSheafDef_9 (S.schemeSheafListDef_5.aux_sym_1013 i) (S.schemeSheafListDef_5.center i) E)
        ?_ ?_
      · rw [h_step_9040]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @mem_of_scheme_sheaf_lem_15 (S.schemeSheafListDef_5.auxDef_136 i) (S.schemeSheafListDef_5.auxDef_136 (i + 1))
          (S.schemeSheafListDef_5.aux_sym_1013 i) h_step_48183 (S.schemeSheafListDef_5.center i) E x hmem hnc

theorem aux_lem_9663
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (i : ℕ) (hi : i ≤ S.aux_sym_272) (x : ↥(S.aux_sym_217 i))
    (hx : ∀ E ∈ S.auxDef_20 i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) :
      Set ↥(S.aux_sym_217 i))) :
    S.auxDef_5775.auxDef_132 i x :=
  aux_le_lem_10116 S hN i hi x hx

private theorem aux_lem_30750 {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (aux_sym_6589 : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := aux_sym_6589
  infer_instance

private theorem aux_lem_3299 {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (aux_sym_6589 : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := aux_sym_6589
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem scheme_lem_100 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact aux_lem_3299 _ _ hf hfg

private theorem eq_of_scheme_sheaf_lem_210 {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem scheme_comap_eq_of_sheaf_lem_2 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (AuxNs6572.schemeSheafDef_9 π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [AuxNs6572.scheme_comap_of_sheaf_lem_21 π Z D]
  exact AuxNs6572.comap_eq_of_scheme_sheaf_lem_60 _ _

private theorem scheme_of_comap_lem {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (aux_sym_5181 : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have h_step_21823 : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have aux_sym_6640 := AuxNs6572.scheme_comap_eq_lem_5 ι₁ (π ⁻¹ᵁ V)
  have aux_sym_6142 := AuxNs6572.scheme_comap_eq_lem_5 ι₀ V
  have hcomp := AuxNs6572.comap_eq_of_scheme_lem_22 (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have h_step_27205 : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine eq_of_scheme_sheaf_lem_210 (π ∣_ V) _ _ ?_
    rw [hcomp, ← aux_sym_6640, aux_sym_5181, aux_sym_6142]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq h_step_27205.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have h_step_37681 : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac h_step_27205
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem aux_eq_lem_4266 (j : ℕ) :
    S.aux_sym_771 j ≫ S.schemeDef_20 j = S.schemeDef_20 (j + 1) := by
  have h := AuxNs6572.AuxStruct71.aux_eq_lem_14680 S.aux_sym_5623 j
  rw [AuxNs2614.aux_eq_lem_2948, AuxNs2614.aux_eq_lem_2948, h,
    CategoryTheory.Category.assoc]

private theorem aux_eq_lem_14402 (i : ℕ) :
    S.auxDef_5199 i ≫ S.auxDef_6486 0 ≫ S.schemeDef_20 0 = S.auxDef_6486 i ≫ S.schemeDef_20 i := by
  induction i with
  | zero => rw [AuxNs2614.aux_eq_lem_8982, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [AuxNs2614.aux_eq_lem_593, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.aux_eq_lem_12530 j, CategoryTheory.Category.assoc,
        aux_eq_lem_4266 S j]

private theorem aux_eq_lem_5967 (i : ℕ) :
    S.auxDef_6826 i ≫ aux_sym_9633 = S.auxDef_10336 i ≫ S.auxDef_6486 i ≫ S.schemeDef_20 i := by
  rw [AuxNs2614.aux_eq_lem_15996, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, AuxNs2614.aux_eq_lem_2116,
    ← aux_eq_lem_14402 S i]

private theorem scheme_le_lem_2
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (j : ℕ) :
    j ≤ S.aux_sym_272 → ∀ a : ↥(S.schemeDef_270 j),
      S.auxDef_5775.auxDef_132 j ((S.auxDef_6486 j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.auxDef_5199 j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [AuxNs2614.aux_eq_lem_8982]
      exact scheme_lem_49
        (CategoryTheory.CategoryStruct.id (S.schemeDef_270 0)) a
  | succ j ih =>
      intro hj a ha
      have h_step_19727 : j < S.aux_sym_272 := Nat.lt_of_succ_le hj
      have h_step_44714 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (j + 1)) := hN (j + 1) hj
      have h_step_38299 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (j + 1)) := inferInstance
      obtain ⟨hnc, aux_sym_446⟩ := (S.auxDef_5775.aux_iff_lem_1991 j ((S.auxDef_6486 (j + 1)).base a)).mp ha
      have h_step_15612 : a ∈ (S.auxDef_6486 (j + 1) ⁻¹ᵁ
          (S.aux_sym_771 j ⁻¹ᵁ (S.sheafDef_18 j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.aux_sym_771 j ∣_ ((S.sheafDef_18 j).support.compl)) :=
        S.auxDef_5775.aux_lem_11261 j h_step_19727
      have aux_sym_5181 : (AlgebraicGeometry.Scheme.Hom.ker (S.auxDef_6486 (j + 1))).comap
            (Scheme.Opens.ι (S.aux_sym_771 j ⁻¹ᵁ (S.sheafDef_18 j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.auxDef_6486 j)).comap
              (Scheme.Opens.ι ((S.sheafDef_18 j).support.compl))).comap
              (S.aux_sym_771 j ∣_ ((S.sheafDef_18 j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.aux_lem_19058 j]
        exact scheme_comap_eq_of_sheaf_lem_2 (S.aux_sym_771 j) (S.sheafDef_18 j) (S.schemeSheafDef_64 j)
      have h_step_36207 : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.auxDef_6486 (j + 1) ⁻¹ᵁ
            (S.aux_sym_771 j ⁻¹ᵁ (S.sheafDef_18 j).support.compl)) ≫ S.auxDef_9120 j) :=
        scheme_of_comap_lem (S.aux_sym_771 j) (S.auxDef_6486 j) (S.auxDef_6486 (j + 1))
          (S.auxDef_9120 j) ((S.sheafDef_18 j).support.compl) (S.aux_eq_lem_12530 j) aux_sym_5181
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.auxDef_9120 j) a) :=
        scheme_lem_100
          (Scheme.Opens.ι (S.auxDef_6486 (j + 1) ⁻¹ᵁ
            (S.aux_sym_771 j ⁻¹ᵁ (S.sheafDef_18 j).support.compl))) (S.auxDef_9120 j)
          ⟨a, h_step_15612⟩ (scheme_lem_49 _ _) (scheme_lem_49 _ _)
      have hb : (S.auxDef_6486 j).base ((S.auxDef_9120 j).base a)
          = (S.aux_sym_771 j).base ((S.auxDef_6486 (j + 1)).base a) := by
        have h := congrArg (fun f : S.schemeDef_270 (j + 1) ⟶ S.aux_sym_217 j => f.base a)
          (S.aux_eq_lem_12530 j)
        simpa using h
      have h_step_20574 : S.auxDef_5775.auxDef_132 j ((S.auxDef_6486 j).base ((S.auxDef_9120 j).base a)) := by
        rw [hb]
        exact aux_sym_446
      have h_step_38333 := ih (Nat.le_of_succ_le hj) ((S.auxDef_9120 j).base a) h_step_20574
      rw [AuxNs2614.aux_eq_lem_593, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact aux_lem_30750 _ _ h_step_38333 h2

private theorem aux_lem_4088 {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem aux_lem_32794 {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (aux_lem_4088 (CategoryTheory.inv ψ))

theorem aux_lem_29935 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (hopen : ∀ j < S.aux_sym_272, IsOpen (S.iUnionDef_7 j))
    (hsmooth : S.auxDef_4441)
    (i : ℕ) (hi : i < S.aux_sym_272) (q : ↥(S.schemeDef_137 i))
    (hq : S.auxDef_5775.auxDef_132 i ((S.auxDef_6486 i).base ((S.auxDef_10336 i).base q))) :
    (S.auxDef_6826 i).base q ∉
      ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have h_step_23599 : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
    S.aux_lem_20554 hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) :=
    S.aux_lem_2318 i
  obtain ⟨e, he⟩ := S.scheme_eq_lem_53 i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.auxDef_10336 i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.auxDef_5448 :=
    AuxNs6572.scheme_lem_44 S
  have hchain := scheme_le_lem_2 S hN i (le_of_lt hi) ((S.auxDef_10336 i).base q) hq
  have aux_sym_4595 : AlgebraicGeometry.Smooth (S.auxDef_6826 i ≫ aux_sym_9633) := by
    rw [aux_eq_lem_5967 S i]
    exact hsmooth i hi
  have h_step_7121 : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.auxDef_6826 i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.auxDef_5448
        ((S.auxDef_5199 i).base ((S.auxDef_10336 i).base q))) := scheme_lem_49 _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.auxDef_10336 i) q) :=
      scheme_lem_49 _ _
    rw [AuxNs2614.aux_eq_lem_15996, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact aux_lem_30750 _ _ (aux_lem_30750 _ _ h1 hchain) h2
  have htop : (S.auxDef_6826 i ≫ aux_sym_9633).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr aux_sym_4595
  have h_step_25738 : q ∈ (S.auxDef_6826 i ≫ aux_sym_9633).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have aux_sym_6822 := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp h_step_25738
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at aux_sym_6822
  have h_step_1153 : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap aux_sym_9633
      ((S.auxDef_6826 i).base q))).FormallySmooth :=
    aux_lem_32794 _ _ aux_sym_6822
  have aux_sym_7472 : (S.auxDef_6826 i).base q ∈ aux_sym_9633.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr h_step_1153
  exact hmem aux_sym_7472

theorem aux_lem_13405 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (hopen : ∀ j < S.aux_sym_272, IsOpen (S.iUnionDef_7 j))
    (hsmooth : S.auxDef_4441)
    (i : ℕ) (hi : i < S.aux_sym_272) (q : ↥(S.schemeDef_137 i))
    (hq : ∀ E ∈ S.auxDef_20 i,
      (S.auxDef_6486 i).base ((S.auxDef_10336 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.aux_sym_217 i)) : Set ↥(S.aux_sym_217 i))) :
    (S.auxDef_6826 i).base q ∉
      ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_step_45022 : S.auxDef_5775.auxDef_132 i ((S.auxDef_6486 i).base ((S.auxDef_10336 i).base q)) :=
    aux_lem_9663 S hN i (le_of_lt hi)
      ((S.auxDef_6486 i).base ((S.auxDef_10336 i).base q)) hq
  exact aux_lem_29935 S hN hopen hsmooth i hi q h_step_45022

end AuxNs2614

private theorem sheaf_le_of_scheme_lem_2 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) :
    ∀ (i : ℕ), i ≤ S.schemeSheafListDef_5.length →
      ∀ E : (S.schemeSheafListDef_5.auxDef_136 i).IdealSheafData, E ∈ S.schemeSheafListDef_5.boundary i →
        ∀ x : ↥(S.schemeSheafListDef_5.auxDef_136 i), x ∈ (E.support : Set ↥(S.schemeSheafListDef_5.auxDef_136 i)) →
          ¬ S.auxDef_5775.auxDef_132 i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.schemeSheafListDef_5.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx aux_sym_446
      have hilt : i < S.schemeSheafListDef_5.length := hi
      rw [S.schemeSheafListDef_5.aux_lem_24678 i hilt, List.mem_append] at hE
      have h_step_42591 := (S.auxDef_5775.aux_iff_lem_1991 i x).mp aux_sym_446
      rcases hE with hE | hE
      · obtain ⟨E', h_step_42058, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.schemeSheafListDef_5.aux_sym_1013 i)).support :
            Set ↥(S.schemeSheafListDef_5.auxDef_136 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (AuxNs6572.comap_le_of_scheme_sheaf_lem_15 (S.schemeSheafListDef_5.aux_sym_1013 i)
              (S.schemeSheafListDef_5.center i) E') hx
        have h_step_8116 : (S.schemeSheafListDef_5.aux_sym_1013 i).base x ∈
            (E'.support : Set ↥(S.schemeSheafListDef_5.auxDef_136 i)) :=
          AuxNs2584.mem_of_scheme_sheaf_lem_14 (S.schemeSheafListDef_5.aux_sym_1013 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' h_step_42058 _ h_step_8116 h_step_42591.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.schemeSheafListDef_5.comap_eq_lem_22 i] at hx
        have h_step_8116 : (S.schemeSheafListDef_5.aux_sym_1013 i).base x ∈
            ((S.schemeSheafListDef_5.center i).support : Set ↥(S.schemeSheafListDef_5.auxDef_136 i)) :=
          AuxNs2584.mem_of_scheme_sheaf_lem_14 (S.schemeSheafListDef_5.aux_sym_1013 i)
            (S.schemeSheafListDef_5.center i) x hx
        exact h_step_42591.1 h_step_8116

theorem of_scheme_sheaf_lem_137 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (i : ℕ) (hi : i ≤ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272)
    (E : ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i).IdealSheafData)
    (hE : E ∈ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_20 i)
    (x : ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)) :
      Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i))) :
    ¬ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775.auxDef_132 i x :=
  sheaf_le_of_scheme_lem_2 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) i hi E hE
    x hx

theorem i_union_mem_of_scheme_lem (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (hopen : ∀ j < (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272,
      IsOpen ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).iUnionDef_7 j))
    (h_step_53513 : (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_3005)
    (i : ℕ) (hi : i < (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272) :
    ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i ≫
          (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base ⁻¹'
        (⋃ E ∈ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_20 i,
          ((E.support : TopologicalSpace.Closeds
              ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)) :
            Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i))) ⊆
      ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6826 i).base ⁻¹'
        ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i ≫
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base q ∈
      ⋃ E ∈ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_20 i,
        ((E.support : TopologicalSpace.Closeds
            ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)) :
          Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i ≫
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base q
      = ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base
          (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base q) :=
    eq_of_scheme_lem_399 _ _ q
  rw [hbase] at hmem
  have hnc := of_scheme_sheaf_lem_137 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i (le_of_lt hi) E hE
    (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base
      (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base q)) hmem
  have h_step_29503 := (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_mem_lem_2381
    (le_of_scheme_lem_72 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) hopen h_step_53513 i (le_of_lt hi)
    (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base q) hnc
  show ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6826 i).base q ∈
    ((aux_sym_6247 aux_sym_9633 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [AuxNs2614.aux_eq_lem_15996, eq_of_scheme_lem_399]
  exact h_step_29503

theorem of_scheme_lem_480 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    (hopen : ∀ j < (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272,
      IsOpen ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).iUnionDef_7 j))
    (hsmooth : (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_4441)
    (h_step_53513 : (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_3005) :
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).iUnionDef := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (i_union_mem_of_scheme_lem A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 hopen h_step_53513 i hi)
  intro q hq
  by_contra hcon
  have h_step_44280 : ∀ E ∈ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_20 i,
      ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base
          (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)) :
          Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := eq_of_scheme_lem_399
      ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i)
      ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y
      aux_sym_9633).aux_lem_13405
    (le_of_scheme_lem_72 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) hopen hsmooth i hi q h_step_44280 hq

theorem aux_lem_22157 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u})
    (hiso : schemeDef_146 A h_step_13798 h_step_52795 aux_sym_4595)
    (hsmooth : schemeDef_141 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_37435 : schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_53513 : schemeDef_39 A h_step_13798 h_step_52795 aux_sym_4595 h_step_37435) :
    schemeDef_80 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  refine of_scheme_lem_480 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 (hiso k Y aux_sym_9633)
    (hsmooth k Y aux_sym_9633) ?_
  exact AuxNs2614.aux_lem_3580
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) (h_step_37435 k Y aux_sym_9633) (h_step_53513 k Y aux_sym_9633)

end AuxNs6572

end
