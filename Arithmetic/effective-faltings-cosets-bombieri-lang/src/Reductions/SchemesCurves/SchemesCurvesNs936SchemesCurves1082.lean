import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_lem_1082 {α : Type u} [TopologicalSpace α] {s : Set α}
    {T : Set s} (h : IsPreirreducible (Subtype.val '' T)) : IsPreirreducible T := by
  intro u v hu core_arithmetic_eq_lem_15176 h_step_hyp_98 h_val_lt_hyp_40
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp core_arithmetic_eq_lem_15176
  obtain ⟨a, h_step_hyp_25766, hau⟩ := h_step_hyp_98
  obtain ⟨b, h_step_hyp_6868, hbv⟩ := h_val_lt_hyp_40
  obtain ⟨w, ⟨t, htT, rfl⟩, hwu, hwv⟩ :=
    h u' v' hu' hv' ⟨(a : α), ⟨a, h_step_hyp_25766, rfl⟩, hau⟩ ⟨(b : α), ⟨b, h_step_hyp_6868, rfl⟩, hbv⟩
  exact ⟨t, htT, hwu, hwv⟩

private theorem ideal_mem_of_prime_scheme_lem {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (P : PrimeSpectrum Γ(X, V)) :
    ∃ hz : hV.fromSpec.base P ∈ V, hV.primeIdealOf ⟨hV.fromSpec.base P, hz⟩ = P := by
  have hz : hV.fromSpec.base P ∈ V := by
    have h : hV.fromSpec.base P ∈ Set.range hV.fromSpec.base := ⟨P, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨hz, hV.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [hV.fromSpec_primeIdealOf]

private theorem ideal_supp_iff_of_scheme_lem_6 {X : Scheme.{u}} (I : X.IdealSheafData)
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
  rw [ideal_supp_iff_lem, ideal_eq_lem_140 I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.ideal ⟨V, hV⟩ ≤ J) hcomap)

private theorem ideal_scheme_le_lem_2 {X : Scheme.{u}} (Z : Closeds ↥X)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) (h_step_hyp_54742 : x ∈ (Z : Set ↥X)) :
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
  exact h_step_hyp_54742

private theorem ideal_scheme_le_of_supp_lem {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have key : ∀ U : X.affineOpens,
      I.ideal U ≤ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    intro U f hf
    have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
        = PrimeSpectrum.vanishingIdeal (U.2.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
    rw [heq, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    obtain ⟨hz, h_step_hyp_8818⟩ := ideal_mem_of_prime_scheme_lem U.2 P
    have hzs : U.2.fromSpec.base P ∈ I.support := h hP
    rw [ideal_supp_iff_of_scheme_lem_6 I U.2 hz, h_step_hyp_8818] at hzs
    exact hzs hf
  exact key

structure SchemesCurvesNs534 {X : Scheme.{u}} (D : X.IdealSheafData) (C : Set X) : Prop where
  isIrreducible : IsIrreducible C
  maximal : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C
  supp_subset_fld : C ⊆ (D.support : Set X)

namespace SchemesCurvesNs534

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem closed_abs_mem_lem (hC : SchemesCurvesNs534 D C) : IsClosed C :=
  closed_prop_of_ideal_irred_lem D hC.isIrreducible hC.supp_subset_fld hC.maximal

theorem irred_eq_lem (hC : SchemesCurvesNs534 D C) :
    closure {hC.isIrreducible.genericPoint} = C :=
  hC.isIrreducible.isGenericPoint_genericPoint hC.closed_abs_mem_lem

theorem schemes_curves_exists_lem_304 (hC : SchemesCurvesNs534 D C) :
    hC.isIrreducible.genericPoint ∈ C := by
  have h : hC.isIrreducible.genericPoint ∈ closure {hC.isIrreducible.genericPoint} :=
    subset_closure (Set.mem_singleton _)
  rwa [hC.irred_eq_lem] at h

theorem irred_prop_lem (hC : SchemesCurvesNs534 D C) {x : X} (hx : x ∈ C) :
    hC.isIrreducible.genericPoint ⤳ x := by
  refine specializes_iff_mem_closure.mpr ?_
  rw [hC.irred_eq_lem]
  exact hx

theorem irred_supp_mem_lem (hC : SchemesCurvesNs534 D C) :
    hC.isIrreducible.genericPoint ∈ (D.support : Set X) :=
  hC.supp_subset_fld hC.schemes_curves_exists_lem_304

end SchemesCurvesNs534

theorem schemes_curves_mem_of_ideal_supp_lem_2 {X : Scheme.{u}} (D : X.IdealSheafData) (x : X)
    (hx : x ∈ (D.support : Set X)) :
    ∃ C : Set X, SchemesCurvesNs534 D C ∧ x ∈ C := by
  have hchain : ∀ c ⊆ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)}, ∀ s ∈ c, s ⊆ ub := by
    intro c h_mem_hyp_1054 hch coeff_ne_zero_of_val_lem
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht⟩ := coeff_ne_zero_of_val_lem
      obtain ⟨y, hy⟩ := (h_mem_hyp_1054 ht).1.nonempty
      exact ⟨y, t, ht, hy⟩
    · rintro u v hu core_arithmetic_eq_lem_15176 ⟨y, ⟨q, hq, polynomial_rings_eq_lem_3176⟩, h_step_hyp_306⟩ ⟨z, ⟨r, hr, hzr⟩, witt_subspace_prop_lem_538⟩
      rcases hch.total hq hr with h | h
      · obtain ⟨w, hw, h_step_hyp_5296⟩ := (h_mem_hyp_1054 hr).1.2 u v hu core_arithmetic_eq_lem_15176 ⟨y, h polynomial_rings_eq_lem_3176, h_step_hyp_306⟩ ⟨z, hzr, witt_subspace_prop_lem_538⟩
        exact ⟨w, ⟨r, hr, hw⟩, h_step_hyp_5296⟩
      · obtain ⟨w, hw, h_step_hyp_5296⟩ := (h_mem_hyp_1054 hq).1.2 u v hu core_arithmetic_eq_lem_15176 ⟨y, polynomial_rings_eq_lem_3176, h_step_hyp_306⟩ ⟨z, h hzr, witt_subspace_prop_lem_538⟩
        exact ⟨w, ⟨q, hq, hw⟩, h_step_hyp_5296⟩
    · exact Set.sUnion_subset fun t ht => (h_mem_hyp_1054 ht).2
  obtain ⟨m, hxm, hm⟩ := zorn_subset_nonempty
    {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)} hchain {x}
    ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr hx⟩
  exact ⟨m, ⟨hm.1.1, fun C' hC' h_step_hyp_30314 h_step_hyp_28376 =>
    Set.Subset.antisymm (hm.2 ⟨hC', h_step_hyp_28376⟩ h_step_hyp_30314) h_step_hyp_30314, hm.1.2⟩, hxm rfl⟩

theorem abs_finite_of_ideal_scheme_lem {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace ↥X]
    (D : X.IdealSheafData) :
    {C : Set X | SchemesCurvesNs534 D C}.Finite := by
  have hfin : (irreducibleComponents ↥((D.support : Set X))).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_step_hyp_6472 : ∀ C ∈ {C : Set X | SchemesCurvesNs534 D C},
      (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) ∈
        irreducibleComponents ↥((D.support : Set X)) := by
    intro C hC
    have h_subset_hyp_152 : C ⊆ (D.support : Set X) := hC.supp_subset_fld
    have h_step_hyp_20024 :
        (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) : Set ↥X) = C :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h_subset_hyp_152)
    have hirr : IsIrreducible (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) := by
      obtain ⟨y, hy⟩ := hC.isIrreducible.nonempty
      refine ⟨⟨⟨y, h_subset_hyp_152 hy⟩, hy⟩, ?_⟩
      apply schemes_curves_prop_lem_1082
      rw [h_step_hyp_20024]
      exact hC.isIrreducible.2
    refine ⟨hirr, ?_⟩
    intro T' hT' hle
    have h1 : IsIrreducible (Subtype.val '' T' : Set ↥X) :=
      hT'.image _ continuous_subtype_val.continuousOn
    have h2 : (Subtype.val '' T' : Set ↥X) ⊆ (D.support : Set X) := by
      rintro _ ⟨t, _, rfl⟩
      exact t.2
    have h3 : C ⊆ (Subtype.val '' T' : Set ↥X) := by
      rw [← h_step_hyp_20024]
      exact Set.image_mono hle
    have h4 := hC.maximal _ h1 h3 h2
    intro t ht
    have hmem : (t : ↥X) ∈ C := by rw [← h4]; exact ⟨t, ht, rfl⟩
    exact hmem
  have hsub : (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X)))) ''
      {C : Set X | SchemesCurvesNs534 D C} ⊆ irreducibleComponents ↥((D.support : Set X)) := by
    rintro _ ⟨C, hC, rfl⟩
    exact h_step_hyp_6472 C hC
  have hinj : Set.InjOn (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))))
      {C : Set X | SchemesCurvesNs534 D C} := by
    intro C1 h1 ArtinGaloisNs674 h2 heq
    have e1 :
        (Subtype.val '' (Subtype.val ⁻¹' C1 : Set ↥((D.support : Set X))) : Set ↥X) = C1 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h1.supp_subset_fld)
    have e2 :
        (Subtype.val '' (Subtype.val ⁻¹' ArtinGaloisNs674 : Set ↥((D.support : Set X))) : Set ↥X) = ArtinGaloisNs674 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h2.supp_subset_fld)
    rw [← e1, ← e2]
    exact congrArg (Set.image Subtype.val) heq
  exact Set.Finite.of_finite_image (hfin.subset hsub) hinj

theorem schemes_curves_ne_of_ideal_lem_8 {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : SchemesCurvesNs420 I) (x : X) : IsIdealPrimeAbsExistsPred4 I x ≠ ⊥ := by
  intro hbot
  rw [supp_iff_of_ideal_scheme_lem] at hI
  refine hI (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x) ?_
  have h_irred_hyp_10 : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have h_closed_hyp_58 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  have hgen : closure {h_irred_hyp_10.genericPoint} = irreducibleComponent x :=
    h_irred_hyp_10.isGenericPoint_genericPoint h_closed_hyp_58
  have hspec : h_irred_hyp_10.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hgen]
    exact mem_irreducibleComponent
  obtain ⟨V, hxV⟩ := Scheme.schemes_curves_mem_of_scheme_lem_12 x
  have h_mem_hyp_1100 : h_irred_hyp_10.genericPoint ∈ (V : X.Opens) := hspec.mem_open (V : X.Opens).isOpen hxV
  have h_step_hyp_57948 : CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) h_irred_hyp_10.genericPoint h_mem_hyp_1100)
      = (CommRingCat.Hom.hom (X.presheaf.stalkSpecializes hspec)).comp
        (CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) x hxV)) := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have h_step_hyp_17252 : IsIdealPrimeAbsExistsPred4 I h_irred_hyp_10.genericPoint = ⊥ := by
    rw [ideal_eq_lem_140 I h_irred_hyp_10.genericPoint V h_mem_hyp_1100, h_step_hyp_57948, ← Ideal.map_map,
      ← ideal_eq_lem_140 I x V hxV, hbot, Ideal.map_bot]
  have hbt : (⊥ : Ideal ↑(X.presheaf.stalk h_irred_hyp_10.genericPoint)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ↑(X.presheaf.stalk h_irred_hyp_10.genericPoint)) ∈
        (⊥ : Ideal ↑(X.presheaf.stalk h_irred_hyp_10.genericPoint)) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hmem : h_irred_hyp_10.genericPoint ∈ I.support :=
    (supp_iff_of_ideal_lem_14 I _).mpr (by rw [h_step_hyp_17252]; exact hbt)
  calc irreducibleComponent x = closure {h_irred_hyp_10.genericPoint} := hgen.symm
    _ ⊆ closure ((I.support : Set ↥X)) :=
        closure_mono (Set.singleton_subset_iff.mpr hmem)
    _ = (I.support : Set ↥X) := I.support.isClosed.closure_eq

theorem schemes_curves_ne_of_ideal_scheme_lem_12 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I) (x : X) : idealIdealDef_62 I x ≠ ⊤ :=
  schemes_curves_ne_of_ideal_lem_4 I x (schemes_curves_ne_of_ideal_lem_8 I hI x)

private theorem ideal_scheme_prop_of_closed_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (D : X.IdealSheafData) {C : Set ↥X} (h_subset_hyp_198 : IsClosed C)
    (h_subset_hyp_152 : C ⊆ (D.support : Set ↥X))
    {W : X.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : SchemesCurvesNs632 p W n) (S : Finset (Fin n))
    (hD : idealSchemeIdealDef_4 D W = c.mvpolyPolyIdealDef_54 S)
    (h_le_hyp_7960 : ∀ y : ↥X, y ∈ W → y ∈ (D.support : Set ↥X) → y ∈ C) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_subset_hyp_198⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
      = D.ideal ⟨W, hW⟩ := by
  refine le_antisymm ?_ ?_
  · have h_integral_hyp_2 : (D.ideal ⟨W, hW⟩).IsRadical :=
      schemes_curves_prop_of_ideal_scheme_lem_324 p hW c D S hD
    have matrix_eq_zero_lem_168 : D.ideal ⟨W, hW⟩ = sInf {P : Ideal Γ(X, W) | D.ideal ⟨W, hW⟩ ≤ P ∧ P.IsPrime} := by
      rw [← Ideal.radical_eq_sInf, h_integral_hyp_2.radical]
    rw [matrix_eq_zero_lem_168]
    refine le_sInf ?_
    rintro P ⟨h_abs_le_hyp_186, hPprime⟩
    obtain ⟨hz, h_step_hyp_8818⟩ := ideal_mem_of_prime_scheme_lem hW ⟨P, hPprime⟩
    have hzs : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ D.support := by
      rw [ideal_supp_iff_of_scheme_lem_6 D hW hz, h_step_hyp_8818]
      exact h_abs_le_hyp_186
    have hzC : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ C := h_le_hyp_7960 _ hz hzs
    have h_card_le_hyp_212 : (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_subset_hyp_198⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
        ≤ (hW.primeIdealOf ⟨_, hz⟩).asIdeal :=
      ideal_scheme_le_lem_2 (⟨C, h_subset_hyp_198⟩ : Closeds ↥X) hW hz hzC
    rw [h_step_hyp_8818] at h_card_le_hyp_212
    exact h_card_le_hyp_212
  · exact ideal_scheme_le_of_supp_lem D (⟨C, h_subset_hyp_198⟩ : Closeds ↥X) h_subset_hyp_152 ⟨W, hW⟩

namespace SchemesCurvesNs534

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem irred_ne_of_ideal_lem [IsLocallyNoetherian X] (hC : SchemesCurvesNs534 D C)
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I) :
    idealIdealDef_62 I hC.isIrreducible.genericPoint ≠ ⊤ :=
  schemes_curves_ne_of_ideal_scheme_lem_12 I hI hC.isIrreducible.genericPoint

variable {k : Type u} [Field k]

theorem disjoint_eq_lem {C' : Set X} (hC : SchemesCurvesNs534 D C) (hC' : SchemesCurvesNs534 D C')
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    (coeff_ne_zero_of_val_lem : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y h_step_hyp_36306 h_mem_hyp_3912
  apply coeff_ne_zero_of_val_lem
  obtain ⟨V, hV, hyV, h_mem_hyp_1100, n, c, j, hD, hspec, h_step_hyp_56198, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    schemes_curves_exists_of_ideal_irred_lem p D hloc hC.isIrreducible hC.supp_subset_fld hC.maximal y h_step_hyp_36306
  have h_step_hyp_30448 : hC'.isIrreducible.genericPoint ⤳ y := hC'.irred_prop_lem h_mem_hyp_3912
  have h_irred_mem_hyp : hC'.isIrreducible.genericPoint ∈ V := h_step_hyp_30448.mem_open V.isOpen hyV
  have h_irred_supp_mem_hyp : hC'.isIrreducible.genericPoint ∈ D.support := hC'.irred_supp_mem_lem
  have h_eventually_hyp_196 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.artinGaloisDef_50 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_irred_mem_hyp⟩).asIdeal →
      P = (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_irred_mem_hyp⟩).asIdeal := by
    intro P hP h_step_hyp_46074 hle
    obtain ⟨hz, h_step_hyp_8818⟩ := ideal_mem_of_prime_scheme_lem hV ⟨P, hP⟩
    have hzs : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ D.support := by
      rw [ideal_supp_iff_of_scheme_lem_6 D hV hz, h_step_hyp_8818]
      rw [c.ideal_eq_lem_158 hV D {j} hD, Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      exact h_step_hyp_46074
    have mvpoly_poly_submodule_exists_lem_6 : (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_irred_mem_hyp⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact hle
    have h_step_hyp_32626 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hC'.isIrreducible.genericPoint := by
      have h_eq_hyp_8970 := mvpoly_poly_submodule_exists_lem_6.map hV.fromSpec.base.hom.continuous
      rwa [hV.fromSpec_primeIdealOf] at h_eq_hyp_8970
    have hclo : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} = C' := by
      refine hC'.maximal _ isIrreducible_singleton.closure ?_ ?_
      · have h1 : {hC'.isIrreducible.genericPoint} ⊆
            closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} :=
          Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_hyp_32626)
        have h2 := closure_mono h1
        rw [closure_closure] at h2
        rw [← hC'.irred_eq_lem]
        exact h2
      · have h3 : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))}
            ⊆ closure ((D.support : Set ↥X)) :=
          closure_mono (Set.singleton_subset_iff.mpr hzs)
        rwa [D.support.isClosed.closure_eq] at h3
    have h_step_hyp_47528 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ C' := by
      rw [← hclo]; exact subset_closure (Set.mem_singleton _)
    have hzeq : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
        = hC'.isIrreducible.genericPoint :=
      (h_step_hyp_32626.antisymm (hC'.irred_prop_lem h_step_hyp_47528)).eq
    have hfin : hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_irred_mem_hyp⟩
        = (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) := by
      rw [← h_step_hyp_8818]
      congr 1
      exact Subtype.ext hzeq.symm
    exact (congrArg PrimeSpectrum.asIdeal hfin).symm
  have e1 := ideal_eq_of_prime_lem_30 p hV c j D hD y
    hC.isIrreducible.genericPoint hyV h_mem_hyp_1100 hspec h_step_hyp_56198 artin_galois_exists_of_submodule_matrix_lem
  have e2 := ideal_eq_of_prime_lem_30 p hV c j D hD y
    hC'.isIrreducible.genericPoint hyV h_irred_mem_hyp h_step_hyp_30448 h_irred_supp_mem_hyp h_eventually_hyp_196
  have hP : hV.primeIdealOf ⟨hC.isIrreducible.genericPoint, h_mem_hyp_1100⟩
      = hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_irred_mem_hyp⟩ :=
    PrimeSpectrum.ext (e1.trans e2.symm)
  have h_mem_hyp_2430 : hC.isIrreducible.genericPoint = hC'.isIrreducible.genericPoint := by
    have h := congrArg (fun q => hV.fromSpec.base q) hP
    simpa only [hV.fromSpec_primeIdealOf] using h
  rw [← hC.irred_eq_lem, ← hC'.irred_eq_lem, h_mem_hyp_2430]

theorem ideal_supp_scheme_exists_lem [TopologicalSpace.NoetherianSpace ↥X] (hC : SchemesCurvesNs534 D C)
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (c : SchemesCurvesNs632 p V n) (j : Fin n),
      idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {j} ∧
      (∀ y : X, y ∈ V → y ∈ (D.support : Set X) → y ∈ C) ∧
      (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X)).ideal ⟨V, hV⟩ = D.ideal ⟨V, hV⟩ ∧
      (∀ W : X.affineOpens, (↑W : X.Opens) ≤ V →
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X)).ideal W = D.ideal W) ∧
      (∀ y : X, y ∈ V →
        IsIdealPrimeAbsExistsPred4 (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X)) y = IsIdealPrimeAbsExistsPred4 D y) := by
  obtain ⟨U, hxU, n, c₀, hU⟩ := hloc x
  have hxs : x ∈ (D.support : Set X) := hC.supp_subset_fld hx
  have h_exists_hyp_400 : ∃ j : Fin n, idealSchemeIdealDef_4 D U = c₀.mvpolyPolyIdealDef_54 {j} := by
    rcases hU with h | h
    · exact absurd hxs (supp_prop_of_ideal_scheme_lem_2 D U h x hxU)
    · exact h
  obtain ⟨j, h_step_hyp_40914⟩ := h_exists_hyp_400
  obtain ⟨B, h_step_hyp_62668, hxB, h_mem_hyp_1060⟩ :
      ∃ B : Set ↥X, IsClosed B ∧ x ∉ B ∧
        ∀ y : ↥X, y ∈ (D.support : Set X) → y ∉ B → y ∈ C := by
    refine ⟨⋃ C'' ∈ {C'' : Set X | SchemesCurvesNs534 D C''} \ {C}, C'', ?_, ?_, ?_⟩
    · refine Set.Finite.isClosed_biUnion
        ((abs_finite_of_ideal_scheme_lem D).subset Set.sdiff_subset) ?_
      intro C'' hC''
      exact hC''.1.closed_abs_mem_lem
    · intro hmem
      obtain ⟨C'', h_step_hyp_7540, h_step_hyp_29904⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp
        (hC.disjoint_eq_lem h_step_hyp_7540.1 p hloc (fun h => h_step_hyp_7540.2 h.symm)) hx h_step_hyp_29904
    · intro y core_arithmetic_eq_lem_9086 h_mem_hyp_1420
      obtain ⟨C'', h_step_hyp_62078, h_step_hyp_12816⟩ := schemes_curves_mem_of_ideal_supp_lem_2 D y core_arithmetic_eq_lem_9086
      by_cases h : C'' = C
      · exact h ▸ h_step_hyp_12816
      · exact absurd (Set.mem_iUnion₂.mpr ⟨C'', ⟨h_step_hyp_62078, h⟩, h_step_hyp_12816⟩) h_mem_hyp_1420
  have h_mem_hyp_1442 : x ∈ (⟨(U : Set ↥X) ∩ Bᶜ, U.isOpen.inter h_step_hyp_62668.isOpen_compl⟩ : X.Opens) :=
    ⟨hxU, hxB⟩
  obtain ⟨V, hxV, h_step_hyp_33630⟩ := Scheme.schemes_curves_le_of_scheme_lem_50 h_mem_hyp_1442
  have hVU : (V : X.Opens) ≤ U := fun y hy => (h_step_hyp_33630 hy).1
  have h_step_hyp_14024 : ∀ y : ↥X, y ∈ (V : X.Opens) → y ∉ B := fun y hy => (h_step_hyp_33630 hy).2
  have h_step_hyp_9514 : idealSchemeIdealDef_4 D (V : X.Opens) = (c₀.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {j} :=
    schemes_curves_eq_of_ideal_lem_314 hVU c₀ D {j} h_step_hyp_40914
  have h_step_hyp_10878 : ∀ y : X, y ∈ (V : X.Opens) → y ∈ (D.support : Set X) → y ∈ C :=
    fun y hy core_arithmetic_eq_lem_9086 => h_mem_hyp_1060 y core_arithmetic_eq_lem_9086 (h_step_hyp_14024 y hy)
  have key : ∀ W : X.affineOpens, (W : X.Opens) ≤ (V : X.Opens) →
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.closed_abs_mem_lem⟩ : Closeds ↥X)).ideal W = D.ideal W := by
    intro W hWV
    have h_step_hyp_6494 : idealSchemeIdealDef_4 D (W : X.Opens)
        = ((c₀.core_arithmetic_prop_of_inj_lem hVU).core_arithmetic_prop_of_inj_lem hWV).mvpolyPolyIdealDef_54 {j} :=
      schemes_curves_eq_of_ideal_lem_314 hWV (c₀.core_arithmetic_prop_of_inj_lem hVU) D {j} h_step_hyp_9514
    exact ideal_scheme_prop_of_closed_lem D hC.closed_abs_mem_lem hC.supp_subset_fld W.2
      ((c₀.core_arithmetic_prop_of_inj_lem hVU).core_arithmetic_prop_of_inj_lem hWV) {j} h_step_hyp_6494
      (fun y hy core_arithmetic_eq_lem_9086 => h_step_hyp_10878 y (hWV hy) core_arithmetic_eq_lem_9086)
  refine ⟨(V : X.Opens), V.2, hxV, n, c₀.core_arithmetic_prop_of_inj_lem hVU, j, h_step_hyp_9514, h_step_hyp_10878, key V le_rfl, ?_, ?_⟩
  · intro W hWV
    exact key W hWV
  · intro y hy
    rw [ideal_eq_lem_140
        (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.closed_abs_mem_lem⟩ : Closeds ↥X)) y V hy,
      ideal_eq_lem_140 D y V hy, key V le_rfl]

theorem ideal_scheme_eq_lem_6 [TopologicalSpace.NoetherianSpace ↥X]
    (hC : SchemesCurvesNs534 D C) (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n),
      idealSchemeIdealDef_4 D U = ⊤ ∨ ∃ j : Fin n, idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    (x : X) (hx : x ∈ C) :
    IsIdealPrimeAbsExistsPred4 (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hC.closed_abs_mem_lem⟩ : TopologicalSpace.Closeds ↥X)) x = IsIdealPrimeAbsExistsPred4 D x := by
  obtain ⟨V, hV, hxV, n, c, j, -, -, -, -, h_step_hyp_11550⟩ := hC.ideal_supp_scheme_exists_lem p hloc x hx
  exact h_step_hyp_11550 x hxV

end SchemesCurvesNs534

end SchemesCurvesNs936
