import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeSheafAlgHomEq
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeMod9
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSubmoduleIdeal
import Reductions.Scheme.SchemeSheafComapLe3
import Reductions.Scheme.SchemeSheafIdeal19
import Reductions.Scheme.SchemeSheafSubmoduleEq8
import Reductions.Scheme.SchemeSheafIUnion
import Reductions.Scheme.SchemeSheafComap3
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset10
import Reductions.Scheme.SchemeComapEq2
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListDefs6
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom8
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafRingHomLe2
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeMvpolyIdeal
import Reductions.Scheme.SchemeSheafFinsetSubset
import Reductions.Scheme.SchemeMvpolyRingHom3
import Reductions.Scheme.SchemeSheafContinuousNonempty
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafComapLt
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.General.AuxLemmas3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem of_scheme_lem_43 {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem of_scheme_lem_181 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem scheme_iff_lem_3 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(aux_sym_6247 f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem scheme_comap_lem_5 {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  AuxNs2584.scheme_comap_lem_6 f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem eq_of_scheme_lem_99 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs3914 k Y aux_sym_9633)
    (h : S.auxDef_5065) : S.auxDef_2053 h = (S.auxDef_5174 h).aux_decl_619 := rfl

private noncomputable def schemeDef_90 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (h_step_45142 : schemeDef_242.{u}) (r : Γ(D.aux_sym_2645, ⊤)) :
    AuxNs5119 k (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι ≫ aux_sym_9633) where
  aux_sym_2645 := (D.aux_sym_2645.basicOpen r).toScheme
  aux_sym_4708 := (D.aux_sym_2645.basicOpen r).ι ≫ D.aux_sym_4708
  emb := D.emb ∣_ D.aux_sym_2645.basicOpen r
  fld_1579 := (AlgebraicGeometry.isAffineOpen_top D.aux_sym_2645).basicOpen r
  fld_1095 := by
    have := D.fld_1095
    have := of_scheme_lem_43 (D.aux_sym_2645.basicOpen r)
    infer_instance
  fld_1483 := inferInstance
  fld_2624 := by
    have : AlgebraicGeometry.IsAffine (D.aux_sym_2645.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.aux_sym_2645).basicOpen r
    exact inferInstance
  fld_441 := inferInstance
  fld_1829 := by
    rw [scheme_comap_lem_5]
    exact D.fld_1829.comap_of_scheme_sheaf_lem_82 _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  sheaf_list_fld := by
    have := D.fld_1095
    have := of_scheme_lem_43 (D.aux_sym_2645.basicOpen r)
    exact h_step_45142 k _ _ inferInstance

private theorem of_scheme_lem_71
    (A : schemeSheafListDef_50.{u}) (hA : AuxNs6718 A) (hw : schemeDef_197 A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : AuxNs5119 k Y p) (D' : AuxNs5119 k Y' p')
    (φ : D'.aux_sym_2645 ⟶ D.aux_sym_2645) (h_step_24536 : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.aux_sym_4708 = D'.aux_sym_4708)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    AuxNs3978 ψ (auxDef_4747 A hw k Y' p' D')
      (auxDef_4747 A hw k Y p D) := by
  have := h_step_24536
  exact of_scheme_lem_477 A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem of_scheme_lem_309 {X : Scheme.{u}} (s : AuxStruct71 X) (Z : Set ↥X)
    (h : s.aux_decl_619.auxDef_8758 Z) : s.auxDef_8758 Z := by
  intro i hi x hx
  have aux_sym_8036 : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.auxDef_136 i)) : Set ↥(s.auxDef_136 i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.aux_lt_lem_395 hi aux_sym_8036
  subst hji
  have h1 := h j (by rw [AuxStruct71.aux_eq_lem_2732]; exact hj) x
    (by rw [AuxStruct71.aux_eq_lem_8744]; exact hx)
  rwa [AuxStruct71.aux_eq_lem_8094] at h1

private theorem of_scheme_lem_481 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] {S T : AuxNs3914 k Y aux_sym_9633} (e : S = T)
    (hS : S.auxDef_5065) (hT : T.auxDef_5065) (Z : Set ↥Y)
    (h : (S.auxDef_5174 hS).auxDef_8758 Z) : (T.auxDef_5174 hT).auxDef_8758 Z := by
  subst e
  exact h

private theorem of_scheme_lem_384 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633) :
    AlgebraicGeometry.QuasiCompact aux_sym_9633 := by
  rw [← D.comp_eq]
  infer_instance

theorem eq_of_scheme_lem_486
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633) (t : ℕ)
    (ht : t < (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272) :
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeSheafComapDef_16 t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact aux_sym_9633 := of_scheme_lem_384 D
  have hiso := AuxNs2584.of_scheme_lem_386 AuxNs2584.aux_lem_9348 hres hB h_step_3470
    (AuxNs2584.aux_lem_31048 (auxDef_8286 hres h_step_3470)) k Y aux_sym_9633 D
  have hle : t ≤ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272 := le_of_lt ht
  have h_step_27135 : NoetherianSpace
      ↥((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).schemeDef_270 t) :=
    AuxNs3914.aux_sym_4934 _
      (AuxNs3914.aux_lem_28306 (D.auxDef_5775 (auxDef_8286 hres h_step_3470))) t hle
  have hopen : IsOpen ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).iUnionDef_7 t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := AuxNs3914.aux_subset_lem_92
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) t hy
  have h2 : y ∈ (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).iUnionDef_7 t :=
    AuxNs2584.mem_of_scheme_lem_33 hres hB h_step_3470 D aux_sym_4595 t ht y h1
  have h3 := AuxNs3914.aux_subset_lem_148
    (D.auxDef_5775 (auxDef_8286 hres h_step_3470)) t h_step_27135 hopen hy
  rw [AuxNs3914.aux_lem_20183, AuxNs3914.aux_eq_lem_3259] at h3
  exact h3 h2

theorem eq_of_scheme_lem_298
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633)
    (hbl : (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5065) (t : ℕ)
    (ht : t < (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).aux_sym_272) :
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5174 hbl).center t = ⊤ := by
  rw [AuxNs3914.aux_eq_lem_5236, AuxNs3914.scheme_lem_67,
    eq_of_scheme_lem_486 hres hB h_step_3470 D aux_sym_4595 t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem eq_zero_of_scheme_lem_10
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (D : AuxNs5119 k Y aux_sym_9633)
    (aux_sym_4595 : AlgebraicGeometry.Smooth aux_sym_9633)
    (hbl : (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5065) :
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5174 hbl).aux_sym_10375 = 0 := by
  by_contra aux_sym_8036
  have h0 : 0 < ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5174 hbl).aux_sym_10375 :=
    Nat.pos_of_ne_zero aux_sym_8036
  have h1 := AuxStruct71.aux_lt_lem_726 _ h0
  have h2 := AuxStruct71.aux_ne_lem_16 _ h0
  rw [AuxNs3914.aux_eq_lem_11673] at h1
  exact h2 (eq_of_scheme_lem_298 hres hB h_step_3470 D aux_sym_4595 hbl _ h1)

private theorem of_scheme_lem_497
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    (hA : AuxNs6718 (auxDef_8286 hres h_step_3470))
    (hw : schemeDef_197 (auxDef_8286 hres h_step_3470))
    (h_step_45142 : schemeDef_242.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFinitePresentation aux_sym_9633]
    (D : AuxNs5119 k Y aux_sym_9633) :
    (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).auxDef_8758
      (↑(aux_sym_6247 aux_sym_9633) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus aux_sym_9633) : Set ↥Y) := by
    by_contra h
    exact hns ((scheme_iff_lem_3 aux_sym_9633 _).mpr h)
  obtain ⟨W, h_step_39023, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus aux_sym_9633).isOpen
  have h_step_22255 :
      D.emb
        ((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x)
        ∈ W := by
    have h2 :
        (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', h_step_4539, h_step_10222, h_step_20768⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.aux_sym_2645)
      (show D.emb
          ((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x)
          ∈ (⟨W, h_step_39023⟩ : D.aux_sym_2645.Opens) from h_step_22255)
  obtain ⟨r, hr⟩ := h_step_4539
  have hyV : (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x ∈
      D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r := by
    have h3 :
        D.emb
          ((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x)
          ∈ D.aux_sym_2645.basicOpen r := by
      rw [hr]; exact h_step_10222
    exact h3
  have h_step_29619 : (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus aux_sym_9633 := by
    intro z hz
    have h3 : D.emb z ∈ D.aux_sym_2645.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := h_step_20768 h3
    rw [hW] at h5
    exact h5
  have h_step_24819 : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.aux_sym_2645).basicOpen r).preimage D.emb
  have h_step_53671 : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι ≫ aux_sym_9633) :=
    of_scheme_lem_181 aux_sym_9633 _ h_step_29619
  have h_step_14533 : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι ≫ aux_sym_9633) :=
    inferInstance
  have hlen0 : (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k
      (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι ≫ aux_sym_9633) (schemeDef_90 D h_step_45142 r)).length = 0 := by
    rw [eq_of_scheme_lem_419, eq_of_scheme_lem_99, AuxStruct71.aux_eq_lem_2732]
    exact eq_zero_of_scheme_lem_10 hres hB h_step_3470 (schemeDef_90 D h_step_45142 r) h_step_53671 _
  have hps := of_scheme_lem_71 (auxDef_8286 hres h_step_3470) hA hw k Y
      (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).toScheme aux_sym_9633
      ((D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι ≫ aux_sym_9633) D (schemeDef_90 D h_step_45142 r)
      (D.aux_sym_2645.basicOpen r).ι (of_scheme_lem_43 (D.aux_sym_2645.basicOpen r))
      (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.aux_sym_2645.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := hps
  have h_step_20235 :
      (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', h_step_2136⟩ := h_step_20235
  obtain ⟨z, aux_sym_10234, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι)
      (g := (auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i)
      x' x h_step_2136
  have hex : ∃ w, w ∈
      (((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι
          ((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι
            ((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535
              i))).support) : Set _) := by
      rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.aux_sym_2645.basicOpen r).ι
          ((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).aux_sym_535 i)) z
          ∈ (↑((auxDef_4747 (auxDef_8286 hres h_step_3470) hw k Y aux_sym_9633 D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem of_scheme_lem_243
    (hres : AuxNs5746.{u}) (hB : (auxDef_8794 hres).AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u})
    (hA : AuxNs6718 (auxDef_8286 hres h_step_3470))
    (hw : schemeDef_197 (auxDef_8286 hres h_step_3470))
    (h_step_45142 : schemeDef_242.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFinitePresentation aux_sym_9633]
    (D : AuxNs5119 k Y aux_sym_9633)
    (hbl : (D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5065) :
    ((D.auxDef_5775 (auxDef_8286 hres h_step_3470)).auxDef_5174 hbl).auxDef_8758
      (↑(aux_sym_6247 aux_sym_9633) : Set ↥Y) := by
  apply of_scheme_lem_309
  have h := of_scheme_lem_497 hres hB h_step_3470 hA hw h_step_45142 D
  rw [eq_of_scheme_lem_419] at h
  exact h

theorem aux_lem_17223 :
    schemeDef_39.{u} auxDef_9400 aux_lem_10751
      aux_lem_16507 aux_lem_22091 aux_lem_26981 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  unfold AuxNs6572.AuxNs2614.auxDef_8375
  have h_step_38193 :
      ((schemeDef_202 aux_lem_10751 aux_lem_16507 aux_lem_22091
          k Y aux_sym_9633).auxDef_5775 auxDef_9400).auxDef_5065 :=
    aux_lem_26465 k Y aux_sym_9633 _
  have key := of_scheme_lem_243 aux_lem_32118
    aux_lem_21910 aux_lem_10754
    (aux_lem_27862 aux_lem_32118 aux_lem_21910
      aux_lem_10754
      (aux_lem_25913 (auxDef_8794 aux_lem_32118) aux_lem_21910))
    aux_lem_26465 aux_lem_14116
    (schemeDef_202 aux_lem_10751 aux_lem_16507 aux_lem_22091
      k Y aux_sym_9633) h_step_38193
  rw [← AuxNs2614.aux_eq_lem_16579]
  exact of_scheme_lem_481
    (of_scheme_lem_416 auxDef_9400 aux_lem_10751
      aux_lem_16507 aux_lem_22091 k Y aux_sym_9633) h_step_38193 _ _ key

end AuxNs6572
