import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafIdealEq10
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheaf2
import Reductions.Scheme.SchemeIUnionEq
import Reductions.Scheme.SchemeSheafRingHom20
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

namespace AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

variable (S : AuxNs3914 k Y aux_sym_9633)

theorem aux_lem_28306 (i : ℕ) (hi : i ≤ S.aux_sym_272) :
    AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i) := by
  have h_step_35653 : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr h_step_35653
  have h_step_43278 : AlgebraicGeometry.IsNoetherian S.aux_sym_2645 :=
    of_scheme_lem_429 S.aux_sym_4708
  have h0 : AlgebraicGeometry.IsNoetherian (S.aux_sym_5623.auxDef_136 0) :=
    of_scheme_lem_251 S.aux_sym_5623.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.aux_sym_5623.auxDef_136 n) :=
      ih (Nat.le_of_succ_le hi)
    exact of_scheme_sheaf_lem_34 (S.aux_sym_5623.aux_lem_28122 n hi)

theorem aux_eq_lem_14329 (j : ℕ) :
    S.auxDef_6486 j = (S.schemeSheafDef_64 j).subschemeι := rfl

private theorem of_scheme_lem_492
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have aux_sym_446 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact aux_sym_446.toIsEmbedding.toIsInducing.noetherianSpace

theorem aux_lem_21143 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 j)) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 j) :=
  of_scheme_lem_492 (S.schemeSheafDef_64 j).subschemeι h

theorem aux_lem_19781 (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (schemeSheafComapDef_18 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i)) := by
  have := h
  exact of_scheme_sheaf_lem_53 _ _ _

def auxDef_3318 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i)) : (S.schemeDef_270 i).Opens :=
  ⟨S.iUnionDef_7 i, h⟩

theorem aux_lem_13284 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i)) :
    ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) =
      S.iUnionDef_7 i := rfl

theorem aux_lem_21741 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)) :
    Disjoint ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.iUnionDef_7 i := hx
  have h2 : x ∈ closure (S.iUnionDef_7 i) := subset_closure h1
  exact hx' h2

theorem aux_eq_lem_16567 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)) :
    ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) ∪
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) = Set.univ := by
  have := hn
  rw [S.aux_lem_13284 i h, S.aux_lem_20183 i, S.aux_eq_lem_3259 i]
  exact Set.union_compl_self _

theorem aux_lem_9976 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)) :
    IsCompl (S.auxDef_3318 i h) (S.auxDef_12812 i) := by
  have hd := S.aux_lem_21741 i h hn
  have hu := S.aux_eq_lem_16567 i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem aux_lem_24136 (i : ℕ) :
    ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) =
      ((S.auxDef_5344 i : TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) :
        Set ↥(S.schemeDef_270 i))ᶜ := rfl

theorem aux_lem_29211 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i))
    (h : IsOpen (S.iUnionDef_7 i)) :
    IsClosed ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
  have := hn
  have hc : ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      = (S.iUnionDef_7 i)ᶜ := by
    rw [S.aux_lem_24136 i, S.aux_eq_lem_3259 i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem aux_subset_lem_91 (i : ℕ) :
    ⇑(S.auxDef_6486 i).base '' (S.iUnionDef_7 i) ⊆
      ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.i_union_eq_lem_14 i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, h_step_32025⟩ := hy
  exact ((S.aux_iff_lem_1941 i C).mp hC).2 ⟨y, h_step_32025, rfl⟩

theorem aux_subset_lem_148 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i))
    (h : IsOpen (S.iUnionDef_7 i)) :
    ((S.schemeSheafComapDef_16 i).support : Set ↥(S.schemeDef_270 i)) ⊆
      ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
  have := hn
  have aux_sym_8282 : ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) =
      (S.iUnionDef_7 i)ᶜ := by
    rw [S.aux_lem_20183 i, S.aux_eq_lem_3259 i]
  have h_step_23859 := (S.auxDef_12812 i).ι.isOpenEmbedding
  have h_step_25206 := h_step_23859.toIsEmbedding.toIsInducing.noetherianSpace
  have h_step_48380 := of_scheme_lem_492
    ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι h_step_25206
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫
        (S.auxDef_12812 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.auxDef_12812 i).ι.base =
      ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) :=
    (S.auxDef_12812 i).range_ι
  rw [S.scheme_comap_lem i, Scheme.Hom.support_ker, aux_sym_8282]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← aux_sym_8282, ← hr]
  exact ⟨_, rfl⟩

theorem aux_lem_20554 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (i : ℕ) (hi : i ≤ S.aux_sym_272) :
    AlgebraicGeometry.IsReduced (S.schemeDef_270 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have aux_sym_5010 : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.aux_sym_5623.isoZero.inv) :=
      inferInstance
    exact scheme_lem_2 (S.emb ≫ S.aux_sym_5623.isoZero.inv)
  | succ n ih =>
    intro hi
    have h_step_23599 : AlgebraicGeometry.IsReduced (S.schemeSheafDef_64 n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (schemeSheafComapDef_18 (S.aux_sym_771 n) (S.sheafDef_18 n) (S.schemeSheafDef_64 n)) :=
      AuxNs6572.of_scheme_sheaf_lem_135
        (S.aux_sym_771 n) (S.sheafDef_18 n) (S.schemeSheafDef_64 n)
    exact of_scheme_sheaf_lem_178 (S.aux_sym_771 n) (S.sheafDef_18 n)
      (S.schemeSheafDef_64 n) (S.aux_sym_5623.aux_lem_28122 n hi)

private theorem eq_of_scheme_lem_429 {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra h_step_45960
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [eq_of_scheme_lem_79]
      exact h_step_45960
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem eq_of_scheme_lem_386 {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [eq_of_scheme_lem_79]
    intro h_step_8231
    obtain ⟨x, rfl⟩ := h_step_8231
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem eq_of_scheme_sheaf_lem_240 {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (aux_sym_5952 : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst aux_sym_5952
  exact scheme_sheaf_exists_lem C hC

private theorem comap_of_scheme_sheaf_lem_6 {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : AuxNs5124 π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (schemeSheafDef_9 π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (schemeSheafDef_9 π Z D).subschemeι ≫ π) :
    AuxNs5124 q (Z.comap j) := by
  subst hD
  have h2 := eq_of_scheme_sheaf_lem_203 j π Z
  have h3 : q = schemeSheafDef j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact comap_of_scheme_sheaf_lem_114 j π Z hπ

private theorem of_scheme_sheaf_lem_310 {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (h_step_24634 : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (h_step_25859 : I.comap W.ι = ⊤)
    (h_step_43406 : A' ⟶ V.toScheme) (h_step_13826 : h_step_43406 ≫ V.ι = g)
    (aux_sym_3522 : AuxNs5124 h_step_43406 (I.comap V.ι)) :
    AuxNs5124 (coprod.desc g j) I := by
  have h_step_32379 : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact eq_of_scheme_lem_429 g j _ _ hdisj hgV h_step_24634
  have h_step_12771 : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact eq_of_scheme_lem_386 g j _ _ hdisj hgV h_step_24634
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_step_32379, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_step_32379⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_step_12771, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_step_12771⟩
  have aux_sym_6793 : δ.hom ≫ (coprod.desc g j ∣_ V) = h_step_43406 := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, h_step_13826]
  have aux_sym_4295 : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : AuxNs5124 (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := aux_sym_3522.of_scheme_lem_190 δ.symm
    rw [← aux_sym_6793, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have h_step_24283 : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← aux_sym_4295, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : AuxNs5124 (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [h_step_25859]
    exact AuxNs5124.sheaf_of_scheme_lem _
  have h_step_36207 : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine AuxNs5124.of_scheme_sheaf_lem_261 (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show AuxNs5124 (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.of_scheme_lem_190 (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show AuxNs5124 (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.of_scheme_lem_190 (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem aux_lem_27200 [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (i : ℕ) (hi : i < S.aux_sym_272)
    (h : IsOpen (S.iUnionDef_7 i))
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) :
    AuxNs5124 (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i)) (S.schemeSheafComapDef_16 i) := by
  have aux_sym_1930 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (i + 1)) := hN (i + 1) hi
  have h_step_2096 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 i) := inferInstance
  have h_step_44853 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (i + 1)) := inferInstance
  have h_step_21051 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) :=
    S.aux_lem_21143 i h_step_2096
  have h_step_44487 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 (i + 1)) :=
    S.aux_lem_21143 (i + 1) h_step_44853
  have h_step_23599 : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
    S.aux_lem_20554 hN i hi.le
  have h_step_4898 : AlgebraicGeometry.QuasiCompact
      (schemeSheafComapDef_18 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i)) :=
    S.aux_lem_19781 i h_step_44853
  have hUc : IsClosed ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
    rw [S.aux_lem_13284 i h]
    exact S.aux_lem_21719 i
  have hFI : S.schemeSheafDef_60 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) := by
    rw [S.scheme_sheaf_eq_lem_20 i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.auxDef_5344 i : TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) :
        Set ↥(S.schemeDef_270 i)) =
      ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
    rw [S.aux_eq_lem_3259 i, S.aux_lem_13284 i h]
  obtain ⟨e, he⟩ := eq_of_scheme_sheaf_lem_240 (S.auxDef_3318 i h) hUc
    (S.schemeSheafDef_60 i) hFI
  have h_step_15343 : AuxNs5124 (S.auxDef_9120 i) (S.sheafComapDef_4 i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.aux_sym_217 (i + 1)) := inferInstance
    have hmono : Mono (S.auxDef_6486 i) := inferInstance
    exact comap_of_scheme_sheaf_lem_6 (S.auxDef_6486 i) (S.aux_sym_771 i) (S.sheafDef_18 i)
      (S.aux_sym_5623.aux_lem_28122 i hi) (S.schemeSheafDef_64 i) (by simp) (S.auxDef_9120 i)
      (S.aux_eq_lem_12530 i)
  have h_step_1720 : ∀ x : ↥(S.schemeDef_270 (i + 1)),
      (S.auxDef_9120 i).base x ∈
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
    have h_step_39968 : IsClosed ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) :=
      S.aux_lem_29211 i h_step_21051 h
    have h_step_29916 : IsClosed (⇑(S.auxDef_6486 i).base ''
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.auxDef_6486 i)).isClosedMap _ h_step_39968
    have hsub : (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))
        ⊆ ⇑(S.auxDef_6486 i).base ''
            ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.aux_subset_lem_91 i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.auxDef_5344 i : TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) :
          Set ↥(S.schemeDef_270 i)) := by
        by_contra hz2
        exact hz (by rw [S.aux_lem_20183 i]; exact hz2)
      rw [S.aux_eq_lem_3259 i] at hz'
      exact hz'
    intro x
    have h1 : (S.auxDef_6486 (i + 1)).base x ∈
        ((S.schemeSheafDef_64 (i + 1)).support : Set ↥(S.aux_sym_217 (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.aux_lem_19058 i,
      of_scheme_sheaf_lem_252 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i)] at h1
    have h2 : closure (⇑(S.aux_sym_771 i).base ⁻¹'
          (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
            ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))))
        ⊆ ⇑(S.aux_sym_771 i).base ⁻¹' (⇑(S.auxDef_6486 i).base ''
            ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (h_step_29916.preimage (S.aux_sym_771 i).base.hom.continuous)
    obtain ⟨v, aux_sym_6589, h_step_3236⟩ := h2 h1
    have h3 : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base x)
        = (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base x) := by
      have hc := congrArg (fun f : S.schemeDef_270 (i + 1) ⟶ S.aux_sym_217 i => f.base x)
        (S.aux_eq_lem_12530 i)
      simpa using hc
    have h4 : (S.auxDef_6486 i).base v = (S.auxDef_6486 i).base ((S.auxDef_9120 i).base x) := by
      rw [h3, h_step_3236]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.auxDef_6486 i)).injective h4
    rw [← h5]
    exact aux_sym_6589
  have h_step_25168 : Set.range ⇑(𝟙 (S.schemeDef_270 (i + 1))).base
      = Set.range ⇑(S.auxDef_9120 i ⁻¹ᵁ (S.auxDef_12812 i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.schemeDef_270 (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact h_step_1720 z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.schemeDef_270 (i + 1) ≅ (S.auxDef_9120 i ⁻¹ᵁ (S.auxDef_12812 i)).toScheme,
      ζ.hom ≫ (S.auxDef_9120 i ⁻¹ᵁ (S.auxDef_12812 i)).ι = 𝟙 (S.schemeDef_270 (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_step_25168, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_step_25168⟩
  have h_step_13826 : (ζ.hom ≫ (S.auxDef_9120 i ∣_ (S.auxDef_12812 i))) ≫ (S.auxDef_12812 i).ι
      = S.auxDef_9120 i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have h_step_25206 : TopologicalSpace.NoetherianSpace ↥((S.auxDef_12812 i).toScheme) :=
    ((S.auxDef_12812 i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have h_step_48380 : TopologicalSpace.NoetherianSpace
      ↥(((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subscheme) :=
    of_scheme_lem_492
      ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι h_step_25206
  have aux_sym_1386 : AlgebraicGeometry.QuasiCompact
      (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have aux_sym_5010 : AlgebraicGeometry.QuasiCompact
      ((((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι) ≫
        (S.auxDef_12812 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_step_34266 : (S.schemeSheafComapDef_16 i).comap (S.auxDef_12812 i).ι
      = (S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι := by
    rw [S.scheme_comap_lem i]
    exact comap_eq_of_scheme_sheaf_lem_60 _ _
  have h_step_4058 : AuxNs5124 (ζ.hom ≫ (S.auxDef_9120 i ∣_ (S.auxDef_12812 i)))
      ((S.schemeSheafComapDef_16 i).comap (S.auxDef_12812 i).ι) := by
    rw [h_step_34266]
    exact (h_step_15343.aux_decl_105 (S.auxDef_12812 i)).of_scheme_lem_190 ζ
  have h_step_25859 : (S.schemeSheafComapDef_16 i).comap (S.auxDef_3318 i h).ι = ⊤ := by
    refine comap_eq_of_scheme_sheaf_lem_177 _ _ ?_
    intro x hx
    have h1 : (S.auxDef_3318 i h).ι.base x ∈
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) :=
      S.aux_subset_lem_148 i h_step_21051 h hx
    have h2 : (S.auxDef_3318 i h).ι.base x ∈
        ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.aux_lem_21741 i h h_step_21051) h2 h1
  refine of_scheme_sheaf_lem_310 (S.auxDef_9120 i) (S.auxDef_10336 i) (S.schemeSheafComapDef_16 i)
      (S.auxDef_12812 i) (S.auxDef_3318 i h) ((S.aux_lem_21741 i h h_step_21051).symm)
      ?_ h_step_1720 ?_ e he h_step_25859 (ζ.hom ≫ (S.auxDef_9120 i ∣_ (S.auxDef_12812 i))) h_step_13826 h_step_4058
  · rw [Set.union_comm]
    exact S.aux_eq_lem_16567 i h h_step_21051
  · intro y
    have hy : (S.auxDef_10336 i).base y ∈ Set.range ⇑(S.auxDef_3318 i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.schemeSheafDef_60 i).subscheme ⟶ S.schemeDef_270 i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def schemeDef_27 (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def schemeDef_121 (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def schemeDef_113 (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := schemeDef_27 A F T
  inv := schemeDef_121 A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [schemeDef_27, schemeDef_121, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [schemeDef_27, schemeDef_121, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [schemeDef_27, schemeDef_121, coprod.inl_desc, coprod.inr_desc]
    · simp [schemeDef_27, schemeDef_121, coprod.inl_desc, coprod.inr_desc]

private theorem eq_of_scheme_lem_424 (A F T : Scheme.{u}) :
    (schemeDef_113 A F T).hom = schemeDef_27 A F T := rfl

theorem aux_lem_33520 (i : ℕ)
    (h : AuxNs5124 (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i)) (S.schemeSheafComapDef_16 i)) :
    AuxNs5124 (S.aux_sym_275 i) (S.aux_sym_4984 i) := by
  have aux_sym_1386 : AlgebraicGeometry.QuasiCompact (S.schemeSheafComapDef_16 i).subschemeι := inferInstance
  have aux_sym_5010 : AlgebraicGeometry.QuasiCompact
      ((S.schemeSheafComapDef_16 i).subschemeι ≫
        (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) := inferInstance
  have aux_sym_5181 : Scheme.Hom.ker (S.schemeSheafComapDef_16 i).subschemeι = S.schemeSheafComapDef_16 i := by simp
  have hl : (S.aux_sym_4984 i).comap (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)
      = S.schemeSheafComapDef_16 i := by
    rw [S.scheme_lem_67 i,
      comap_eq_of_scheme_lem_30 (Y := S.schemeDef_44 i) (S.schemeSheafComapDef_16 i).subschemeι, aux_sym_5181]
  have hr : (S.aux_sym_4984 i).comap (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) = ⊤ := by
    rw [S.scheme_lem_67 i,
      comap_eq_of_scheme_lem_11 (Y := S.schemeDef_44 i) (S.schemeSheafComapDef_16 i).subschemeι]
  have h₁ : AuxNs5124 (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i))
      ((S.aux_sym_4984 i).comap (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) := by
    rw [hl]; exact h
  have h₂ : AuxNs5124 (𝟙 (S.schemeDef_44 i))
      ((S.aux_sym_4984 i).comap (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i)) := by
    rw [hr]; exact sheaf_of_scheme_lem_7 _
  have aux_sym_5060 := AuxNs5124.of_scheme_sheaf_lem h₁ h₂
  have hcomp :
      (schemeDef_113 (S.schemeDef_270 (i + 1)) (S.schemeDef_137 i) (S.schemeDef_44 i)).hom ≫
          coprod.map (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i)) (𝟙 (S.schemeDef_44 i)) =
        S.aux_sym_275 i := by
    refine coprod.hom_ext ?_ ?_
    · simp [eq_of_scheme_lem_424, schemeDef_27, AuxNs3914.aux_sym_275,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [eq_of_scheme_lem_424, schemeDef_27, AuxNs3914.aux_sym_275,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := aux_sym_5060.of_scheme_lem_190
    (schemeDef_113 (S.schemeDef_270 (i + 1)) (S.schemeDef_137 i) (S.schemeDef_44 i))
  rw [hcomp] at hfin
  exact hfin

end AuxNs3914

def AuxNs3914.schemeDef_271 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs3914 k Y aux_sym_9633) : Prop :=
  ∀ i < S.aux_sym_272, IsOpen (S.iUnionDef_7 i)

def AuxNs3914.schemeDef_84 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs3914 k Y aux_sym_9633) : Prop :=
  ∀ i ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i)

theorem of_scheme_lem_388 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] (S : AuxNs3914 k Y aux_sym_9633)
    (hiso : AuxNs3914.schemeDef_271 S) (h_step_16721 : AuxNs3914.schemeDef_84 S) :
    S.auxDef_5065 := by
  intro i hi
  rw [S.aux_eq_lem_7515 i]
  exact AuxNs3914.aux_lem_33520 S i
    (AuxNs3914.aux_lem_27200 S i hi (hiso i hi) h_step_16721)

def schemeDef_48 (A : schemeSheafListDef_50.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AuxNs5119 k Y aux_sym_9633),
    AuxNs3914.schemeDef_271 (D.auxDef_5775 A)

theorem of_scheme_lem_310 (A : schemeSheafListDef_50.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : AuxNs5119 k Y aux_sym_9633) :
    AuxNs3914.schemeDef_84 (D.auxDef_5775 A) := by
  intro i hi
  exact AuxNs3914.aux_lem_28306 (D.auxDef_5775 A) i hi

theorem aux_lem_7470 (A : schemeSheafListDef_50.{u}) (h : schemeDef_48 A) :
    schemeDef_197 A := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ D
  exact of_scheme_lem_388 (D.auxDef_5775 A) (h k Y aux_sym_9633 D)
    (of_scheme_lem_310 A k Y aux_sym_9633 D)

def schemeSheafDef_26 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem scheme_sheaf_lem_3 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    schemeSheafDef_26 f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem eq_of_scheme_lem_338 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((schemeSheafDef_26 f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [scheme_sheaf_lem_3]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem eq_of_scheme_lem_493 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((schemeSheafDef_26 f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [eq_of_scheme_lem_338 f C, hC.closure_eq]

theorem of_scheme_lem_125 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  of_scheme_lem_104 p inferInstance hC

theorem scheme_sheaf_lem_21 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have h_step_43590 : AlgebraicGeometry.IsReduced X := of_scheme_lem_123 p
  obtain ⟨e, he⟩ := scheme_sheaf_exists_lem
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

variable (S : AuxNs3914 k Y aux_sym_9633)

def schemeDef_20 (i : ℕ) : S.aux_sym_217 i ⟶ Spec (CommRingCat.of k) :=
  S.aux_sym_5623.aux_sym_535 i ≫ S.aux_sym_4708

theorem aux_eq_lem_2948 (i : ℕ) :
    S.schemeDef_20 i = S.aux_sym_5623.aux_sym_535 i ≫ S.aux_sym_4708 := rfl

def schemeDef_42 (i : ℕ) : S.schemeDef_270 i ⟶ Spec (CommRingCat.of k) :=
  S.auxDef_6486 i ≫ S.schemeDef_20 i

theorem aux_eq_lem_5145 (i : ℕ) :
    S.schemeDef_42 i = S.auxDef_6486 i ≫ S.schemeDef_20 i := rfl

theorem aux_lem_23027 (i : ℕ) (hi : i ≤ S.aux_sym_272) :
    AlgebraicGeometry.LocallyOfFiniteType (S.schemeDef_20 i) := by
  have key : ∀ j : ℕ, j ≤ S.aux_sym_272 →
      AlgebraicGeometry.LocallyOfFiniteType (S.aux_sym_5623.aux_sym_535 j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [AuxStruct71.aux_eq_lem_621]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.aux_sym_5623.aux_sym_535 n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 n) :=
        S.aux_lem_28306 n (Nat.le_of_succ_le hn)
      have h_step_1732 : AlgebraicGeometry.IsProper (S.aux_sym_5623.aux_sym_1013 n) :=
        aux_lem_32509 (S.aux_sym_217 n) (S.aux_sym_217 (n + 1)) (S.aux_sym_5623.aux_sym_1013 n)
          (S.sheafDef_18 n) (S.aux_sym_5623.aux_lem_28122 n hn)
      have h_step_31949 : AlgebraicGeometry.LocallyOfFiniteType (S.aux_sym_5623.aux_sym_1013 n) :=
        inferInstance
      rw [AuxStruct71.aux_eq_lem_14680]
      infer_instance
  have := key i hi
  rw [S.aux_eq_lem_2948 i]
  infer_instance

theorem aux_lem_3424 (i : ℕ) (hi : i ≤ S.aux_sym_272) :
    AlgebraicGeometry.LocallyOfFiniteType (S.schemeDef_42 i) := by
  have h_step_21305 : AlgebraicGeometry.LocallyOfFiniteType (S.schemeDef_20 i) :=
    S.aux_lem_23027 i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.auxDef_6486 i) := inferInstance
  rw [S.aux_eq_lem_5145 i]
  infer_instance

end AuxNs3914

end AuxNs6572

end
