import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

variable {α : Type*} [TopologicalSpace α]

private theorem schemes_curves_eq_lem_1800 {R S : Type*} [CommRing R] [CommRing S] [_root_.IsReduced S]
    (φ : R →+* S) : (RingHom.ker φ).radical = RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have hx : φ x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, hx⟩

theorem closed_prop_lem_24 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    IsClosed (⋃₀ S) := by
  have hfin : S.Finite :=
    Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents) hS
  rw [Set.sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion ?_
  intro s hs
  apply isClosed_of_mem_irreducibleComponents
  exact hS hs

theorem schemes_curves_prop_lem_400 [NoetherianSpace α]
    (S : Set (Set α)) :
    IsOpen ((⋃₀ (irreducibleComponents α \ S))ᶜ) :=
  (closed_prop_lem_24 Set.sdiff_subset).isOpen_compl

theorem schemes_curves_subset_lem_18 (S : Set (Set α)) :
    (⋃₀ (irreducibleComponents α \ S))ᶜ ⊆ ⋃₀ S := by
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hmem : x ∈ irreducibleComponent x := by apply mem_irreducibleComponent
  have hcomp : irreducibleComponent x ∈ irreducibleComponents α := by
    apply irreducibleComponent_mem_irreducibleComponents
  by_cases hC : irreducibleComponent x ∈ S
  · exact ⟨irreducibleComponent x, hC, hmem⟩
  · exact (hx ⟨irreducibleComponent x, ⟨hcomp, hC⟩, hmem⟩).elim

theorem schemes_curves_eq_lem_3446 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    closure ((⋃₀ (irreducibleComponents α \ S))ᶜ) = ⋃₀ S := by
  have h_step_hyp_25990 : IsClosed (⋃₀ (irreducibleComponents α \ S)) :=
    closed_prop_lem_24 Set.sdiff_subset
  apply Set.Subset.antisymm
  · exact closure_minimal (schemes_curves_subset_lem_18 S)
      (closed_prop_lem_24 hS)
  · rintro x ⟨C, hCS, hxC⟩
    have h_step_hyp_61598 : C ∈ irreducibleComponents α := hS hCS
    have h_step_hyp_45642 : IsIrreducible C := h_step_hyp_61598.1
    have hnot : ¬ C ⊆ ⋃₀ (irreducibleComponents α \ S) := by
      intro hsub
      have hfin : (irreducibleComponents α \ S).Finite :=
        Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents)
          Set.sdiff_subset
      obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp h_step_hyp_45642 hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by rwa [hfin.coe_toFinset])
      have hD' : D ∈ irreducibleComponents α \ S := hfin.mem_toFinset.mp hD
      have h_step_hyp_8570 : D ⊆ C := h_step_hyp_61598.2 hD'.1.1 hCD
      exact hD'.2 (by rw [Set.Subset.antisymm h_step_hyp_8570 hCD]; exact hCS)
    obtain ⟨y, h_step_hyp_36306, h_step_hyp_43908⟩ := Set.not_subset.mp hnot
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨z, hz, h_coeff_ne_hyp, h_eq_hyp_194⟩ := h_step_hyp_45642.2 o (⋃₀ (irreducibleComponents α \ S))ᶜ ho
      h_step_hyp_25990.isOpen_compl ⟨x, hxC, hxo⟩ ⟨y, h_step_hyp_36306, h_step_hyp_43908⟩
    exact ⟨z, h_coeff_ne_hyp, h_eq_hyp_194⟩

theorem ideal_scheme_eq_lem_16 {X : Scheme.{u}} {Z₁ Z₂ : Closeds ↥X}
    (h : (Z₁ : Set ↥X) = (Z₂ : Set ↥X)) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ = Scheme.IdealSheafData.vanishingIdeal Z₂ := by
  have IsConvexMeasureExistsPred82 : Z₁ = Z₂ := SetLike.coe_injective h
  rw [IsConvexMeasureExistsPred82]

def schemeSchemeDef_26 (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) : X.Opens :=
  ⟨(⋃₀ (irreducibleComponents ↥X \ S))ᶜ,
    schemes_curves_prop_lem_400 S⟩

@[simp]
theorem schemes_curves_eq_of_scheme_lem_670 (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) :
    (schemeSchemeDef_26 X S : Set ↥X) = (⋃₀ (irreducibleComponents ↥X \ S))ᶜ :=
  rfl

private theorem scheme_eq_lem_66 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show (Scheme.Hom.ker g).radical ≤
    Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (CommRingCat.Hom.hom (g.app U.1))
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  have := AlgebraicGeometry.IsReduced.component_reduced (X := X) (g ⁻¹ᵁ U.1)
  have hle : (Scheme.Hom.ker g).ideal U ≤ RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
    unfold AlgebraicGeometry.Scheme.Hom.ker
    exact Scheme.IdealSheafData.ideal_ofIdeals_le _ U
  rw [Scheme.IdealSheafData.radical_ideal]
  calc ((Scheme.Hom.ker g).ideal U).radical
      ≤ (RingHom.ker (CommRingCat.Hom.hom (g.app U.1))).radical := Ideal.radical_mono hle
    _ = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := schemes_curves_eq_lem_1800 _

private theorem ideal_scheme_eq_of_supp_lem_4 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] {Z : Closeds ↥Y}
    (IsConvexMeasureExistsPred82 : ((Scheme.Hom.ker g).support : Set ↥Y) = (Z : Set ↥Y)) :
    Scheme.Hom.ker g = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← ideal_scheme_eq_lem_16 IsConvexMeasureExistsPred82, Scheme.IdealSheafData.vanishingIdeal_support,
    scheme_eq_lem_66 g]

theorem ideal_scheme_eq_lem_80 {X X' : Scheme.{u}} (f : X' ⟶ X)
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced X']
    [NoetherianSpace ↥X] [NoetherianSpace ↥X'] [AlgebraicGeometry.Flat f]
    {S : Set (Set ↥X)} (hS : S ⊆ irreducibleComponents ↥X)
    {Z : Closeds ↥X} (IsConvexMeasureExistsPred82 : (Z : Set ↥X) = ⋃₀ S)
    {Z' : Closeds ↥X'} (hZ' : (Z' : Set ↥X') = f.base ⁻¹' (⋃₀ S)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal Z' := by
  have polynomial_rings_eq_lem_774 : QuasiCompact (schemeSchemeDef_26 X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have norm_le_lem_540 : QuasiCompact (f ⁻¹ᵁ schemeSchemeDef_26 X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have h_step_hyp_53996 : closure ((schemeSchemeDef_26 X S : X.Opens) : Set ↥X) = (Z : Set ↥X) := by
    rw [schemes_curves_eq_of_scheme_lem_670, IsConvexMeasureExistsPred82]
    exact schemes_curves_eq_lem_3446 hS
  have h1 : (schemeSchemeDef_26 X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    apply ideal_scheme_eq_of_supp_lem_4
    rw [Scheme.Hom.support_ker, ← h_step_hyp_53996]
    congr 1
    exact Scheme.Opens.range_ι _
  have h_step_hyp_36430 :
      closure ((f ⁻¹ᵁ schemeSchemeDef_26 X S : X'.Opens) : Set ↥X') = (Z' : Set ↥X') := by
    have polynomial_rings_eq_lem_148 : IsClosed (⇑f.base ⁻¹' (⋃₀ S)) := by
      rw [← hZ']; exact Z'.2
    rw [hZ']
    show closure (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ))
        = ⇑f.base ⁻¹' (⋃₀ S)
    apply Set.Subset.antisymm
    · exact closure_minimal
        (Set.preimage_mono (schemes_curves_subset_lem_18 S)) polynomial_rings_eq_lem_148
    · intro x' hx'
      have hx'' : f.base x' ∈ ⋃₀ S := hx'
      obtain ⟨C, hCS, hfx⟩ := hx''
      have h_step_hyp_61598 : C ∈ irreducibleComponents ↥X := hS hCS
      obtain ⟨η, hη⟩ :=
        QuasiSober.sober h_step_hyp_61598.1 (isClosed_of_mem_irreducibleComponents C h_step_hyp_61598)
      have h_mem_hyp_1120 : η ∈ (⋃₀ (irreducibleComponents ↥X \ S))ᶜ := by
        rintro ⟨D, ⟨h_step_hyp_872, h_mem_hyp_3828⟩, h_eq_hyp_2760⟩
        have hCD : C ⊆ D := by
          rw [← hη]
          exact (isClosed_of_mem_irreducibleComponents D h_step_hyp_872).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr h_eq_hyp_2760)
        have h_step_hyp_8570 : D ⊆ C := h_step_hyp_61598.2 h_step_hyp_872.1 hCD
        exact h_mem_hyp_3828 (Set.Subset.antisymm hCD h_step_hyp_8570 ▸ hCS)
      have hspec : η ⤳ f.base x' := by
        rw [specializes_iff_mem_closure, hη]
        exact hfx
      obtain ⟨y', h_step_hyp_57900, h_step_hyp_57326⟩ := AlgebraicGeometry.Flat.generalizingMap f hspec
      have h_mem_hyp_3588 : f.base y' ∈ ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ) := by
        rw [h_step_hyp_57326]; exact h_mem_hyp_1120
      have h_mem_hyp_1924 : y' ∈ (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ)) := h_mem_hyp_3588
      exact closure_mono (Set.singleton_subset_iff.mpr h_mem_hyp_1924)
        (specializes_iff_mem_closure.mp h_step_hyp_57900)
  have h2 : (f ⁻¹ᵁ schemeSchemeDef_26 X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z' := by
    apply ideal_scheme_eq_of_supp_lem_4
    rw [Scheme.Hom.support_ker, ← h_step_hyp_36430]
    congr 1
    exact Scheme.Opens.range_ι _
  have hpb := isPullback_morphismRestrict f (schemeSchemeDef_26 X S)
  have h4 := schemes_curves_eq_of_scheme_lem_1090 hpb
  rw [← h1, ← h2, h4]

end SchemesCurvesNs936
