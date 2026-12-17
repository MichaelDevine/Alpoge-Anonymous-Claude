import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem aux_lem_22080 {α : Type u} [TopologicalSpace α] {s : Set α}
    {T : Set s} (h : IsPreirreducible (Subtype.val '' T)) : IsPreirreducible T := by
  intro u v hu aux_sym_6589 h_step_73 h_step_52567
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp aux_sym_6589
  obtain ⟨a, h_step_22780, hau⟩ := h_step_73
  obtain ⟨b, h_step_6004, hbv⟩ := h_step_52567
  obtain ⟨w, ⟨t, htT, rfl⟩, hwu, hwv⟩ :=
    h u' v' hu' hv' ⟨(a : α), ⟨a, h_step_22780, rfl⟩, hau⟩ ⟨(b : α), ⟨b, h_step_6004, rfl⟩, hbv⟩
  exact ⟨t, htT, hwu, hwv⟩

private theorem eq_of_scheme_lem_105 {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (P : PrimeSpectrum Γ(X, V)) :
    ∃ hz : hV.fromSpec.base P ∈ V, hV.primeIdealOf ⟨hV.fromSpec.base P, hz⟩ = P := by
  have hz : hV.fromSpec.base P ∈ V := by
    have h : hV.fromSpec.base P ∈ Set.range hV.fromSpec.base := ⟨P, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨hz, hV.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [hV.fromSpec_primeIdealOf]

private theorem iff_of_scheme_sheaf_lem_23 {X : Scheme.{u}} (I : X.IdealSheafData)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra ↑Γ(X, V) ↑(X.presheaf.stalk x) :=
    RingHom.toAlgebra (X.presheaf.germ V x hx).hom
  have : IsLocalization.AtPrime ↑(X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hcomap : Ideal.comap (X.presheaf.germ V x hx).hom
      (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
      = (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    have h := IsLocalization.AtPrime.under_maximalIdeal (R := ↑Γ(X, V))
      (S := ↑(X.presheaf.stalk x)) (I := (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    exact h
  rw [local_ring_iff_of_sheaf_lem, ideal_eq_of_sheaf_lem_2 I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.ideal ⟨V, hV⟩ ≤ J) hcomap)

private theorem scheme_sheaf_le_lem_3 {X : Scheme.{u}} (Z : Closeds ↥X)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) (h_step_48475 : x ∈ (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      = PrimeSpectrum.vanishingIdeal (hV.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
  intro f hf
  rw [heq, PrimeSpectrum.mem_vanishingIdeal] at hf
  refine hf (hV.primeIdealOf ⟨x, hx⟩) ?_
  have : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ (Z : Set ↥X)
  rw [this]
  exact h_step_48475

private theorem scheme_sheaf_le_lem_6 {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have key : ∀ U : X.affineOpens,
      I.ideal U ≤ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    intro U f hf
    have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
        = PrimeSpectrum.vanishingIdeal (U.2.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
    rw [heq, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    obtain ⟨hz, h_step_7754⟩ := eq_of_scheme_lem_105 U.2 P
    have hzs : U.2.fromSpec.base P ∈ I.support := h hP
    rw [iff_of_scheme_sheaf_lem_23 I U.2 hz, h_step_7754] at hzs
    exact hzs hf
  exact key

structure AuxNs3751 {X : Scheme.{u}} (D : X.IdealSheafData) (C : Set X) : Prop where
  isIrreducible : IsIrreducible C
  maximal : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C
  fld_910 : C ⊆ (D.support : Set X)

namespace AuxNs3751

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem aux_lem_288 (hC : AuxNs3751 D C) : IsClosed C :=
  of_scheme_sheaf_lem_82 D hC.isIrreducible hC.fld_910 hC.maximal

theorem aux_eq_lem_209 (hC : AuxNs3751 D C) :
    closure {hC.isIrreducible.genericPoint} = C :=
  hC.isIrreducible.isGenericPoint_genericPoint hC.aux_lem_288

theorem aux_mem_lem_2726 (hC : AuxNs3751 D C) :
    hC.isIrreducible.genericPoint ∈ C := by
  have h : hC.isIrreducible.genericPoint ∈ closure {hC.isIrreducible.genericPoint} :=
    subset_closure (Set.mem_singleton _)
  rwa [hC.aux_eq_lem_209] at h

theorem aux_lem_380 (hC : AuxNs3751 D C) {x : X} (hx : x ∈ C) :
    hC.isIrreducible.genericPoint ⤳ x := by
  refine specializes_iff_mem_closure.mpr ?_
  rw [hC.aux_eq_lem_209]
  exact hx

theorem aux_mem_lem_2178 (hC : AuxNs3751 D C) :
    hC.isIrreducible.genericPoint ∈ (D.support : Set X) :=
  hC.fld_910 hC.aux_mem_lem_2726

end AuxNs3751

theorem mem_of_scheme_sheaf_lem_8 {X : Scheme.{u}} (D : X.IdealSheafData) (x : X)
    (hx : x ∈ (D.support : Set X)) :
    ∃ C : Set X, AuxNs3751 D C ∧ x ∈ C := by
  have hchain : ∀ c ⊆ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)}, ∀ s ∈ c, s ⊆ ub := by
    intro c h_step_13127 hch aux_sym_8036
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht⟩ := aux_sym_8036
      obtain ⟨y, hy⟩ := (h_step_13127 ht).1.nonempty
      exact ⟨y, t, ht, hy⟩
    · rintro u v hu aux_sym_6589 ⟨y, ⟨q, hq, aux_sym_4921⟩, h_step_241⟩ ⟨z, ⟨r, hr, hzr⟩, aux_sym_6080⟩
      rcases hch.total hq hr with h | h
      · obtain ⟨w, hw, h_step_4654⟩ := (h_step_13127 hr).1.2 u v hu aux_sym_6589 ⟨y, h aux_sym_4921, h_step_241⟩ ⟨z, hzr, aux_sym_6080⟩
        exact ⟨w, ⟨r, hr, hw⟩, h_step_4654⟩
      · obtain ⟨w, hw, h_step_4654⟩ := (h_step_13127 hq).1.2 u v hu aux_sym_6589 ⟨y, aux_sym_4921, h_step_241⟩ ⟨z, h hzr, aux_sym_6080⟩
        exact ⟨w, ⟨q, hq, hw⟩, h_step_4654⟩
    · exact Set.sUnion_subset fun t ht => (h_step_13127 ht).2
  obtain ⟨m, hxm, hm⟩ := zorn_subset_nonempty
    {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)} hchain {x}
    ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr hx⟩
  exact ⟨m, ⟨hm.1.1, fun C' hC' h_step_26757 h_step_25089 =>
    Set.Subset.antisymm (hm.2 ⟨hC', h_step_25089⟩ h_step_26757) h_step_26757, hm.1.2⟩, hxm rfl⟩

theorem of_scheme_sheaf_lem_78 {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace ↥X]
    (D : X.IdealSheafData) :
    {C : Set X | AuxNs3751 D C}.Finite := by
  have hfin : (irreducibleComponents ↥((D.support : Set X))).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_step_5657 : ∀ C ∈ {C : Set X | AuxNs3751 D C},
      (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) ∈
        irreducibleComponents ↥((D.support : Set X)) := by
    intro C hC
    have h_step_30178 : C ⊆ (D.support : Set X) := hC.fld_910
    have h_step_17717 :
        (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) : Set ↥X) = C :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h_step_30178)
    have hirr : IsIrreducible (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) := by
      obtain ⟨y, hy⟩ := hC.isIrreducible.nonempty
      refine ⟨⟨⟨y, h_step_30178 hy⟩, hy⟩, ?_⟩
      apply aux_lem_22080
      rw [h_step_17717]
      exact hC.isIrreducible.2
    refine ⟨hirr, ?_⟩
    intro T' hT' hle
    have h1 : IsIrreducible (Subtype.val '' T' : Set ↥X) :=
      hT'.image _ continuous_subtype_val.continuousOn
    have h2 : (Subtype.val '' T' : Set ↥X) ⊆ (D.support : Set X) := by
      rintro _ ⟨t, _, rfl⟩
      exact t.2
    have h3 : C ⊆ (Subtype.val '' T' : Set ↥X) := by
      rw [← h_step_17717]
      exact Set.image_mono hle
    have h4 := hC.maximal _ h1 h3 h2
    intro t ht
    have hmem : (t : ↥X) ∈ C := by rw [← h4]; exact ⟨t, ht, rfl⟩
    exact hmem
  have hsub : (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X)))) ''
      {C : Set X | AuxNs3751 D C} ⊆ irreducibleComponents ↥((D.support : Set X)) := by
    rintro _ ⟨C, hC, rfl⟩
    exact h_step_5657 C hC
  have hinj : Set.InjOn (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))))
      {C : Set X | AuxNs3751 D C} := by
    intro C1 h1 aux_sym_2246 h2 heq
    have e1 :
        (Subtype.val '' (Subtype.val ⁻¹' C1 : Set ↥((D.support : Set X))) : Set ↥X) = C1 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h1.fld_910)
    have e2 :
        (Subtype.val '' (Subtype.val ⁻¹' aux_sym_2246 : Set ↥((D.support : Set X))) : Set ↥X) = aux_sym_2246 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h2.fld_910)
    rw [← e1, ← e2]
    exact congrArg (Set.image Subtype.val) heq
  exact Set.Finite.of_finite_image (hfin.subset hsub) hinj

theorem ne_of_sheaf_lem_3 {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AuxNs2963 I) (x : X) : sheafIdealDef I x ≠ ⊥ := by
  intro hbot
  rw [iff_of_scheme_sheaf_lem] at hI
  refine hI (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x) ?_
  have h_step_4537 : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have h_step_19373 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  have hgen : closure {h_step_4537.genericPoint} = irreducibleComponent x :=
    h_step_4537.isGenericPoint_genericPoint h_step_19373
  have hspec : h_step_4537.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hgen]
    exact mem_irreducibleComponent
  obtain ⟨V, hxV⟩ := Scheme.mem_of_scheme_lem_11 x
  have h_step_13653 : h_step_4537.genericPoint ∈ (V : X.Opens) := hspec.mem_open (V : X.Opens).isOpen hxV
  have h_step_51265 : CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) h_step_4537.genericPoint h_step_13653)
      = (CommRingCat.Hom.hom (X.presheaf.stalkSpecializes hspec)).comp
        (CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) x hxV)) := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have h_step_15225 : sheafIdealDef I h_step_4537.genericPoint = ⊥ := by
    rw [ideal_eq_of_sheaf_lem_2 I h_step_4537.genericPoint V h_step_13653, h_step_51265, ← Ideal.map_map,
      ← ideal_eq_of_sheaf_lem_2 I x V hxV, hbot, Ideal.map_bot]
  have hbt : (⊥ : Ideal ↑(X.presheaf.stalk h_step_4537.genericPoint)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ↑(X.presheaf.stalk h_step_4537.genericPoint)) ∈
        (⊥ : Ideal ↑(X.presheaf.stalk h_step_4537.genericPoint)) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hmem : h_step_4537.genericPoint ∈ I.support :=
    (iff_of_sheaf_lem_13 I _).mpr (by rw [h_step_15225]; exact hbt)
  calc irreducibleComponent x = closure {h_step_4537.genericPoint} := hgen.symm
    _ ⊆ closure ((I.support : Set ↥X)) :=
        closure_mono (Set.singleton_subset_iff.mpr hmem)
    _ = (I.support : Set ↥X) := I.support.isClosed.closure_eq

theorem ne_of_scheme_sheaf_lem_6 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : AuxNs2963 I) (x : X) : aux_sym_9990 I x ≠ ⊤ :=
  ne_of_sheaf_lem I x (ne_of_sheaf_lem_3 I hI x)

private theorem scheme_sheaf_eq_of_finset_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (D : X.IdealSheafData) {C : Set ↥X} (h_step_42087 : IsClosed C)
    (h_step_30178 : C ⊆ (D.support : Set ↥X))
    {W : X.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : AuxNs4495 p W n) (S : Finset (Fin n))
    (hD : schemeSheafComapDef_13 D W = c.finsetDef_119 S)
    (h_step_28534 : ∀ y : ↥X, y ∈ W → y ∈ (D.support : Set ↥X) → y ∈ C) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_step_42087⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
      = D.ideal ⟨W, hW⟩ := by
  refine le_antisymm ?_ ?_
  · have h_step_3470 : (D.ideal ⟨W, hW⟩).IsRadical :=
      of_scheme_sheaf_lem_164 p hW c D S hD
    have aux_sym_5952 : D.ideal ⟨W, hW⟩ = sInf {P : Ideal Γ(X, W) | D.ideal ⟨W, hW⟩ ≤ P ∧ P.IsPrime} := by
      rw [← Ideal.radical_eq_sInf, h_step_3470.radical]
    rw [aux_sym_5952]
    refine le_sInf ?_
    rintro P ⟨h_step_39703, hPprime⟩
    obtain ⟨hz, h_step_7754⟩ := eq_of_scheme_lem_105 hW ⟨P, hPprime⟩
    have hzs : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ D.support := by
      rw [iff_of_scheme_sheaf_lem_23 D hW hz, h_step_7754]
      exact h_step_39703
    have hzC : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ C := h_step_28534 _ hz hzs
    have h_step_26588 : (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_step_42087⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
        ≤ (hW.primeIdealOf ⟨_, hz⟩).asIdeal :=
      scheme_sheaf_le_lem_3 (⟨C, h_step_42087⟩ : Closeds ↥X) hW hz hzC
    rw [h_step_7754] at h_step_26588
    exact h_step_26588
  · exact scheme_sheaf_le_lem_6 D (⟨C, h_step_42087⟩ : Closeds ↥X) h_step_30178 ⟨W, hW⟩

namespace AuxNs3751

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem ne_of_sheaf_lem_5 [IsLocallyNoetherian X] (hC : AuxNs3751 D C)
    (I : X.IdealSheafData) (hI : AuxNs2963 I) :
    aux_sym_9990 I hC.isIrreducible.genericPoint ≠ ⊤ :=
  ne_of_scheme_sheaf_lem_6 I hI hC.isIrreducible.genericPoint

variable {k : Type u} [Field k]

theorem aux_lem_25 {C' : Set X} (hC : AuxNs3751 D C) (hC' : AuxNs3751 D C')
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    (aux_sym_8036 : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y h_step_32025 h_step_50458
  apply aux_sym_8036
  obtain ⟨V, hV, hyV, h_step_13653, n, c, j, hD, hspec, h_step_49749, aux_sym_2099⟩ :=
    ideal_le_of_sheaf_lem p D hloc hC.isIrreducible hC.fld_910 hC.maximal y h_step_32025
  have h_step_26869 : hC'.isIrreducible.genericPoint ⤳ y := hC'.aux_lem_380 h_step_50458
  have h_step_23856 : hC'.isIrreducible.genericPoint ∈ V := h_step_26869.mem_open V.isOpen hyV
  have h_step_41112 : hC'.isIrreducible.genericPoint ∈ D.support := hC'.aux_mem_lem_2178
  have h_step_48220 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.aux_sym_271 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_step_23856⟩).asIdeal →
      P = (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_step_23856⟩).asIdeal := by
    intro P hP h_step_40667 hle
    obtain ⟨hz, h_step_7754⟩ := eq_of_scheme_lem_105 hV ⟨P, hP⟩
    have hzs : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ D.support := by
      rw [iff_of_scheme_sheaf_lem_23 D hV hz, h_step_7754]
      rw [c.ideal_eq_of_sheaf_finset_lem hV D {j} hD, Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      exact h_step_40667
    have aux_sym_2720 : (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_step_23856⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact hle
    have h_step_28749 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hC'.isIrreducible.genericPoint := by
      have h_step_51411 := aux_sym_2720.map hV.fromSpec.base.hom.continuous
      rwa [hV.fromSpec_primeIdealOf] at h_step_51411
    have hclo : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} = C' := by
      refine hC'.maximal _ isIrreducible_singleton.closure ?_ ?_
      · have h1 : {hC'.isIrreducible.genericPoint} ⊆
            closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} :=
          Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_28749)
        have h2 := closure_mono h1
        rw [closure_closure] at h2
        rw [← hC'.aux_eq_lem_209]
        exact h2
      · have h3 : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))}
            ⊆ closure ((D.support : Set ↥X)) :=
          closure_mono (Set.singleton_subset_iff.mpr hzs)
        rwa [D.support.isClosed.closure_eq] at h3
    have h_step_42021 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ C' := by
      rw [← hclo]; exact subset_closure (Set.mem_singleton _)
    have hzeq : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
        = hC'.isIrreducible.genericPoint :=
      (h_step_28749.antisymm (hC'.aux_lem_380 h_step_42021)).eq
    have hfin : hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_step_23856⟩
        = (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) := by
      rw [← h_step_7754]
      congr 1
      exact Subtype.ext hzeq.symm
    exact (congrArg PrimeSpectrum.asIdeal hfin).symm
  have e1 := ideal_comap_of_sheaf_lem_2 p hV c j D hD y
    hC.isIrreducible.genericPoint hyV h_step_13653 hspec h_step_49749 aux_sym_2099
  have e2 := ideal_comap_of_sheaf_lem_2 p hV c j D hD y
    hC'.isIrreducible.genericPoint hyV h_step_23856 h_step_26869 h_step_41112 h_step_48220
  have hP : hV.primeIdealOf ⟨hC.isIrreducible.genericPoint, h_step_13653⟩
      = hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_step_23856⟩ :=
    PrimeSpectrum.ext (e1.trans e2.symm)
  have h_step_31441 : hC.isIrreducible.genericPoint = hC'.isIrreducible.genericPoint := by
    have h := congrArg (fun q => hV.fromSpec.base q) hP
    simpa only [hV.fromSpec_primeIdealOf] using h
  rw [← hC.aux_eq_lem_209, ← hC'.aux_eq_lem_209, h_step_31441]

theorem scheme_sheaf_le_lem_8 [TopologicalSpace.NoetherianSpace ↥X] (hC : AuxNs3751 D C)
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (c : AuxNs4495 p V n) (j : Fin n),
      schemeSheafComapDef_13 D V = c.finsetDef_119 {j} ∧
      (∀ y : X, y ∈ V → y ∈ (D.support : Set X) → y ∈ C) ∧
      (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X)).ideal ⟨V, hV⟩ = D.ideal ⟨V, hV⟩ ∧
      (∀ W : X.affineOpens, (↑W : X.Opens) ≤ V →
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X)).ideal W = D.ideal W) ∧
      (∀ y : X, y ∈ V →
        sheafIdealDef (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X)) y = sheafIdealDef D y) := by
  obtain ⟨U, hxU, n, c₀, hU⟩ := hloc x
  have hxs : x ∈ (D.support : Set X) := hC.fld_910 hx
  have h_step_51537 : ∃ j : Fin n, schemeSheafComapDef_13 D U = c₀.finsetDef_119 {j} := by
    rcases hU with h | h
    · exact absurd hxs (of_scheme_sheaf_lem_19 D U h x hxU)
    · exact h
  obtain ⟨j, h_step_36136⟩ := h_step_51537
  obtain ⟨B, h_step_55484, hxB, h_step_13224⟩ :
      ∃ B : Set ↥X, IsClosed B ∧ x ∉ B ∧
        ∀ y : ↥X, y ∈ (D.support : Set X) → y ∉ B → y ∈ C := by
    refine ⟨⋃ C'' ∈ {C'' : Set X | AuxNs3751 D C''} \ {C}, C'', ?_, ?_, ?_⟩
    · refine Set.Finite.isClosed_biUnion
        ((of_scheme_sheaf_lem_78 D).subset Set.sdiff_subset) ?_
      intro C'' hC''
      exact hC''.1.aux_lem_288
    · intro hmem
      obtain ⟨C'', h_step_6607, h_step_26405⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp
        (hC.aux_lem_25 h_step_6607.1 p hloc (fun h => h_step_6607.2 h.symm)) hx h_step_26405
    · intro y aux_sym_3988 h_step_17361
      obtain ⟨C'', h_step_54958, h_step_11324⟩ := mem_of_scheme_sheaf_lem_8 D y aux_sym_3988
      by_cases h : C'' = C
      · exact h ▸ h_step_11324
      · exact absurd (Set.mem_iUnion₂.mpr ⟨C'', ⟨h_step_54958, h⟩, h_step_11324⟩) h_step_17361
  have h_step_17751 : x ∈ (⟨(U : Set ↥X) ∩ Bᶜ, U.isOpen.inter h_step_55484.isOpen_compl⟩ : X.Opens) :=
    ⟨hxU, hxB⟩
  obtain ⟨V, hxV, h_step_29619⟩ := Scheme.le_of_scheme_lem_33 h_step_17751
  have hVU : (V : X.Opens) ≤ U := fun y hy => (h_step_29619 hy).1
  have h_step_12375 : ∀ y : ↥X, y ∈ (V : X.Opens) → y ∉ B := fun y hy => (h_step_29619 hy).2
  have h_step_8360 : schemeSheafComapDef_13 D (V : X.Opens) = (c₀.aux_decl_105 hVU).finsetDef_119 {j} :=
    eq_of_sheaf_finset_lem_3 hVU c₀ D {j} h_step_36136
  have h_step_9551 : ∀ y : X, y ∈ (V : X.Opens) → y ∈ (D.support : Set X) → y ∈ C :=
    fun y hy aux_sym_3988 => h_step_13224 y aux_sym_3988 (h_step_12375 y hy)
  have key : ∀ W : X.affineOpens, (W : X.Opens) ≤ (V : X.Opens) →
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.aux_lem_288⟩ : Closeds ↥X)).ideal W = D.ideal W := by
    intro W hWV
    have h_step_5674 : schemeSheafComapDef_13 D (W : X.Opens)
        = ((c₀.aux_decl_105 hVU).aux_decl_105 hWV).finsetDef_119 {j} :=
      eq_of_sheaf_finset_lem_3 hWV (c₀.aux_decl_105 hVU) D {j} h_step_8360
    exact scheme_sheaf_eq_of_finset_lem D hC.aux_lem_288 hC.fld_910 W.2
      ((c₀.aux_decl_105 hVU).aux_decl_105 hWV) {j} h_step_5674
      (fun y hy aux_sym_3988 => h_step_9551 y (hWV hy) aux_sym_3988)
  refine ⟨(V : X.Opens), V.2, hxV, n, c₀.aux_decl_105 hVU, j, h_step_8360, h_step_9551, key V le_rfl, ?_, ?_⟩
  · intro W hWV
    exact key W hWV
  · intro y hy
    rw [ideal_eq_of_sheaf_lem_2
        (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.aux_lem_288⟩ : Closeds ↥X)) y V hy,
      ideal_eq_of_sheaf_lem_2 D y V hy, key V le_rfl]

theorem scheme_sheaf_eq_lem_4 [TopologicalSpace.NoetherianSpace ↥X]
    (hC : AuxNs3751 D C) (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 D U = ⊤ ∨ ∃ j : Fin n, schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    (x : X) (hx : x ∈ C) :
    sheafIdealDef (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hC.aux_lem_288⟩ : TopologicalSpace.Closeds ↥X)) x = sheafIdealDef D x := by
  obtain ⟨V, hV, hxV, n, c, j, -, -, -, -, h_step_10145⟩ := hC.scheme_sheaf_le_lem_8 p hloc x hx
  exact h_step_10145 x hxV

end AuxNs3751

end AuxNs6572
