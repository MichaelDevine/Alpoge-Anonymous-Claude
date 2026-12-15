import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_mem_of_ideal_scheme_lem_16 {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem schemes_curves_mem_of_ideal_scheme_lem_24 {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem schemes_curves_eq_of_scheme_lem_674 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.schemeDef_92 Y k' q g).boundary.get (schemeDef_28 T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.schemeDef_92 Y k' q g).boundary.get (schemeDef_28 T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_336 T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem schemes_curves_eq_of_scheme_lem_362 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary (J.image (schemeDef_28 T Y k' q g)) =
      (idealIdealDef_14 T.boundary J).comap g := by
  rw [schemes_curves_mem_of_ideal_lem_32, schemes_curves_mem_of_ideal_lem_32, schemes_curves_mem_of_ideal_scheme_lem_24]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [schemes_curves_eq_of_scheme_lem_674]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← schemes_curves_eq_of_scheme_lem_674 T Y k' q g j]
    exact le_iSup_of_le (schemeDef_28 T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem supp_eq_of_scheme_lem (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary
          (J.image (schemeDef_28 T Y k' q g))).support :
        Set ↥(T.schemeDef_92 Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) := by
  have h : idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary (J.image (schemeDef_28 T Y k' q g))
      = (idealIdealDef_14 T.boundary J).comap g := schemes_curves_eq_of_scheme_lem_362 T Y k' q g J
  have h2 : (↑((idealIdealDef_14 T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    supp_eq_of_ideal_scheme_lem g (idealIdealDef_14 T.boundary J)
  rw [h]
  exact h2

theorem supp_iff_of_scheme_lem (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary (J.image (schemeDef_28 T Y k' q g)) ↔
      SchemesCurvesNs172 C' (⇑g ⁻¹' (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := supp_iff_of_ideal_scheme_lem_4 (T.schemeDef_92 Y k' q g).boundary
      (J.image (schemeDef_28 T Y k' q g)) C'
  rw [supp_eq_of_scheme_lem T Y k' q g J] at h1
  exact h1

theorem SchemesCurvesNs172.closed_abs_mem_lem {Y : Scheme.{u}} {C S : Set ↥Y} (h : SchemesCurvesNs172 C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have polynomial_rings_eq_lem_148 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp polynomial_rings_eq_lem_148

theorem SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8 {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : SchemesCurvesNs172 C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have polynomial_rings_eq_lem_148 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have h_closed_hyp_86 : IsClosed C := closure_eq_iff_isClosed.mp polynomial_rings_eq_lem_148
  exact QuasiSober.sober hirr h_closed_hyp_86

private theorem schemes_curves_prop_lem_984 {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu core_arithmetic_eq_lem_15176 h_step_hyp_18298 h_ne_zero_hyp_1830
  obtain ⟨x, hxU, hxu⟩ := h_step_hyp_18298
  obtain ⟨y, hyU, hyv⟩ := h_ne_zero_hyp_1830
  obtain ⟨t₁, h_step_hyp_55796, h_step_hyp_11136⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, h_eq_hyp_4896, h_step_hyp_56856⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | coeff_ne_zero_of_val_lem
  · obtain ⟨z, hzt, h_step_hyp_12164⟩ := hirr t₁ h_step_hyp_55796 u v hu core_arithmetic_eq_lem_15176 ⟨x, h_step_hyp_11136, hxu⟩ ⟨y, h_step_hyp_56856, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_step_hyp_55796, hzt⟩, h_step_hyp_12164⟩
  · rcases hcc h_step_hyp_55796 h_eq_hyp_4896 coeff_ne_zero_of_val_lem with h | h
    · obtain ⟨z, hzt, h_step_hyp_12164⟩ := hirr t₂ h_eq_hyp_4896 u v hu core_arithmetic_eq_lem_15176 ⟨x, h h_step_hyp_11136, hxu⟩ ⟨y, h_step_hyp_56856, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, h_eq_hyp_4896, hzt⟩, h_step_hyp_12164⟩
    · obtain ⟨z, hzt, h_step_hyp_12164⟩ := hirr t₁ h_step_hyp_55796 u v hu core_arithmetic_eq_lem_15176 ⟨x, h_step_hyp_11136, hxu⟩ ⟨y, h h_step_hyp_56856, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_step_hyp_55796, hzt⟩, h_step_hyp_12164⟩

theorem schemes_curves_subset_of_irred_scheme_lem {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (h_step_hyp_146 : A ⊆ S) :
    ∃ C : Set ↥Y, SchemesCurvesNs172 C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c h_mem_hyp_1054 hcc core_arithmetic_mem_lem_832
    obtain ⟨t, htc⟩ := core_arithmetic_mem_lem_832
    have coeff_ne_zero_of_val_lem : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (h_mem_hyp_1054 htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨coeff_ne_zero_of_val_lem, schemes_curves_prop_lem_984 c hcc
        fun s hs => (h_mem_hyp_1054 hs).1.2⟩, Set.sUnion_subset fun s hs => (h_mem_hyp_1054 hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, h_step_hyp_146⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' h_le_hyp_6648 h_step_hyp_28376
  exact subset_antisymm (hmax.2 ⟨hC', h_step_hyp_28376⟩ h_le_hyp_6648) h_le_hyp_6648

theorem SchemesCurvesNs172.schemes_curves_eq_of_cont_lem_4 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : SchemesCurvesNs172 C' (⇑g ⁻¹' S)) {val_fld_48 : ↥Y} (h_step_hyp_30254 : IsGenericPoint val_fld_48 C') :
    SchemesCurvesNs172 (closure {g val_fld_48}) S ∧ Set.MapsTo (⇑g) C' (closure {g val_fld_48}) := by
  have h_irred_subset_hyp : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := h_irred_subset_hyp
  have h_step_hyp_30184 : closure ({val_fld_48} : Set ↥Y) = C' := h_step_hyp_30254
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have h_step_hyp_6472 : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have h_mem_hyp_2034 : val_fld_48 ∈ C' := by
    rw [← h_step_hyp_30184]
    exact subset_closure rfl
  have h_step_hyp_2866 : g val_fld_48 ∈ S := hsub h_mem_hyp_2034
  have h_supp_subset_hyp_10 : closure ({g val_fld_48} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_step_hyp_2866)
  have h_irred_hyp_2 : IsIrreducible (closure ({g val_fld_48} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g val_fld_48} : Set ↥X)) := by
    intro y hy
    refine h_step_hyp_6472 y val_fld_48 ?_
    rw [h_step_hyp_30184]
    exact hy
  have h_card_le_hyp_212 : IsIrreducible (closure ({g val_fld_48} : Set ↥X)) ∧
      closure ({g val_fld_48} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g val_fld_48} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g val_fld_48} : Set ↥X) := by
    refine ⟨h_irred_hyp_2, h_supp_subset_hyp_10, ?_⟩
    intro E hE hDE h_log_sum_mem_hyp_16
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have h_step_hyp_15200 : closure ({η} : Set ↥X) = closure E := hη
    have h_mem_hyp_1572 : g val_fld_48 ∈ E := hDE (subset_closure rfl)
    have h_step_hyp_4580 : (η : ↥X) ⤳ g val_fld_48 := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [h_step_hyp_15200]
      exact subset_closure h_mem_hyp_1572
    obtain ⟨h_step_hyp_36140, hspec, h_mem_hyp_2110⟩ := hg h_step_hyp_4580
    have h_step_hyp_560 : g h_step_hyp_36140 = η := h_mem_hyp_2110
    have h_step_hyp_30448 : val_fld_48 ∈ closure ({h_step_hyp_36140} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have h_subset_hyp_118 : closure E ⊆ S := hS.closure_subset_iff.mpr h_log_sum_mem_hyp_16
    have h_step_hyp_51202 : closure ({h_step_hyp_36140} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g h_step_hyp_36140} : Set ↥X) := h_step_hyp_6472 z h_step_hyp_36140 hz
      rw [h_step_hyp_560, h_step_hyp_15200] at h3
      exact h_subset_hyp_118 h3
    have h_step_hyp_38568 : C' ⊆ closure ({h_step_hyp_36140} : Set ↥Y) := by
      rw [← h_step_hyp_30184]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_step_hyp_30448) isClosed_closure
    have heq : closure ({h_step_hyp_36140} : Set ↥Y) = C' :=
      hmax (closure ({h_step_hyp_36140} : Set ↥Y)) isIrreducible_singleton.closure h_step_hyp_38568 h_step_hyp_51202
    have h_mem_hyp_310 : h_step_hyp_36140 ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have h_mem_hyp_2888 : η ∈ closure ({g val_fld_48} : Set ↥X) := by
      have h4 := hmaps h_mem_hyp_310
      rwa [h_step_hyp_560] at h4
    have h_subset_hyp_34 : closure E ⊆ closure ({g val_fld_48} : Set ↥X) := by
      rw [← h_step_hyp_15200]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_2888) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure h_subset_hyp_34) hDE
  exact ⟨h_card_le_hyp_212, hmaps⟩

theorem schemes_curves_mem_of_closed_scheme_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : SchemesCurvesNs172 C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, SchemesCurvesNs172 C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (val_fld_48 : ↥Y) (ξ : ↥X), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have h_sum_eq_hyp_14 : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8 hC hS
  have h_step_hyp_26808 : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, h_step_hyp_22746⟩ := hC
  have h_step_hyp_25626 : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [h_step_hyp_26808]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr h_step_hyp_25626
  obtain ⟨y₀, h_step_hyp_60026, h_step_hyp_130⟩ := hg hspec
  have h_step_hyp_13664 : g y₀ = ξ := h_step_hyp_130
  have h_mem_hyp_1954 : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp h_step_hyp_60026
  have h_mem_hyp_1594 : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [h_step_hyp_26808] at h1
  have h_mem_hyp_156 : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [h_step_hyp_13664]; exact hCS h_mem_hyp_1594
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_156) h_sum_eq_hyp_14
  obtain ⟨C', hC', h_step_hyp_3852⟩ :=
    schemes_curves_subset_of_irred_scheme_lem (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have h_mem_hyp_2102 : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact h_step_hyp_3852 (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := SchemesCurvesNs172.schemes_curves_eq_of_cont_lem_4 g hg hS hC' hζ
    obtain ⟨h_irred_hyp_54, h_step_hyp_51202, -⟩ := hcomp
    have h_step_hyp_5916 : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [h_step_hyp_5916]; exact h_mem_hyp_2102
    have core_arithmetic_eq_lem_23628 := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at core_arithmetic_eq_lem_23628
    rw [h_step_hyp_13664] at core_arithmetic_eq_lem_23628
    have h_subset_hyp_152 : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← h_step_hyp_26808]
      exact closure_minimal (Set.singleton_subset_iff.mpr core_arithmetic_eq_lem_23628) isClosed_closure
    exact h_step_hyp_22746 (closure ({g ζ} : Set ↥X)) h_irred_hyp_54 h_subset_hyp_152 h_step_hyp_51202
  obtain ⟨h_step_hyp_11688, h_norm_hyp_150⟩ := SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8 hC' h_sum_eq_hyp_14
  have h_step_hyp_13822 : Set.MapsTo (⇑g) C' C := by
    have h7 := (SchemesCurvesNs172.schemes_curves_eq_of_cont_lem_4 g hg hS hC' h_norm_hyp_150).2
    rwa [key h_step_hyp_11688 h_norm_hyp_150] at h7
  refine ⟨C', hC', h_step_hyp_3852 h_mem_hyp_1954, h_step_hyp_13822, ?_⟩
  intro ζ ξ₂ h_step_hyp_5926 h_step_hyp_16422
  have h_dvd_hyp_98 : closure ({g ζ} : Set ↥X) = C := key ζ h_step_hyp_5926
  have h_eq_hyp_32 : closure ({ξ₂} : Set ↥X) = C := h_step_hyp_16422
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [h_eq_hyp_32, ← h_dvd_hyp_98]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have matrix_linear_eq_zero_lem_508 : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [h_dvd_hyp_98, ← h_eq_hyp_32]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr matrix_linear_eq_zero_lem_508).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem schemes_curves_prop_of_ideal_scheme_lem_52 {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def idealSchemeDef_24 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (schemes_curves_prop_of_ideal_scheme_lem_52 W g).choose

theorem schemes_curves_prop_of_ideal_scheme_lem_360 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (idealSchemeDef_24 W g) (W.comap g).subschemeι W.subschemeι g :=
  (schemes_curves_prop_of_ideal_scheme_lem_52 W g).choose_spec

theorem schemes_curves_eq_of_ideal_scheme_lem_844 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    idealSchemeDef_24 W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (schemes_curves_prop_of_ideal_scheme_lem_360 W g).w

theorem schemes_curves_exists_of_scheme_lem_30 (T : SchemesCurvesNs932.{u}) (_hT : T.CoreArithmeticModelNs)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_step_hyp_9242 : (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
      (J.image (schemeDef_28 T Y k' q g))) :
    ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    (idealIdealDef_14 T.boundary J).support.2
  have hcomp : SchemesCurvesNs172 C'
      (⇑g ⁻¹' (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme)) :=
    (supp_iff_of_scheme_lem T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨h_poly_hyp_58, h_step_hyp_19986⟩ := SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8 hcomp hS'
  obtain ⟨h_poly_hyp_52, hmaps⟩ := SchemesCurvesNs172.schemes_curves_eq_of_cont_lem_4 g hg hS hcomp h_step_hyp_19986
  refine ⟨closure ({g h_poly_hyp_58} : Set ↥T.scheme),
    (supp_iff_of_ideal_scheme_lem_4 T.boundary J (closure ({g h_poly_hyp_58} : Set ↥T.scheme))).mpr h_poly_hyp_52, hmaps, ?_⟩
  intro val_fld_48 ξ h_step_hyp_30254 hξ
  have h1 : val_fld_48 = h_poly_hyp_58 := h_step_hyp_30254.eq h_step_hyp_19986
  have h2 : IsGenericPoint (g h_poly_hyp_58) (closure ({g h_poly_hyp_58} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem schemes_curves_exists_of_scheme_lem_32 (T : SchemesCurvesNs932.{u}) (_hT : T.CoreArithmeticModelNs)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_step_hyp_9242 : (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
        (J.image (schemeDef_28 T Y k' q g)),
      y ∈ C' ∧
        ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    (idealIdealDef_14 T.boundary J).support.2
  have val_fld_5594 : SchemesCurvesNs172 C (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    (supp_iff_of_ideal_scheme_lem_4 T.boundary J C).mp hC
  obtain ⟨C', h_mem_hyp_4326, h_mem_hyp_3912, hmaps, hgen⟩ :=
    schemes_curves_mem_of_closed_scheme_lem_2 g hg hS val_fld_5594 y hy
  exact ⟨C', (supp_iff_of_scheme_lem T Y k' q g J C').mpr h_mem_hyp_4326, h_mem_hyp_3912, hgen⟩

private def idealSchemeDef_62 {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem schemes_curves_prop_of_closed_scheme_lem_10 {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem scheme_eq_of_ideal_lem_16 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((idealSchemeDef_62 W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((idealSchemeDef_62 W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((idealSchemeDef_62 W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (idealSchemeDef_24 W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (schemes_curves_eq_of_ideal_scheme_lem_844 W g)
  have h_closed_hyp_32 : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(idealSchemeDef_24 W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [h_closed_hyp_32]
    exact hA.preimage (idealSchemeDef_24 W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : idealSchemeDef_62 (W.comap g) (⇑g ⁻¹' A) hopen
      = idealSchemeDef_24 W g ⁻¹ᵁ idealSchemeDef_62 W A hA := by
    apply TopologicalSpace.Opens.ext
    exact h_closed_hyp_32
  rw [hV]
  have h_step_hyp_56404 := (AlgebraicGeometry.isPullback_morphismRestrict (idealSchemeDef_24 W g)
    (idealSchemeDef_62 W A hA)).paste_vert (schemes_curves_prop_of_ideal_scheme_lem_360 W g)
  have := schemes_curves_prop_of_scheme_lem_746 h_step_hyp_56404
  exact (schemes_curves_eq_of_scheme_lem_1090 h_step_hyp_56404).symm

theorem schemes_curves_prop_of_scheme_lem_244 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J)
    (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ h_step_hyp_44972 : IsOpen (⇑(idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary
            (J.image (schemeDef_28 T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (J.image (schemeDef_28 T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).comap g =
        idealIdealSchemeDef_28 (T.schemeDef_92 Y k' q g).boundary
          (J.image (schemeDef_28 T Y k' q g))
          {C' : Set ↥Y | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (J.image (schemeDef_28 T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_hyp_44972 := by
  classical
  have := hT.schemes_curves_eq_lem_40
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have h_closed_hyp_14 : IsClosed (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    (idealIdealDef_14 T.boundary J).support.2
  have h_closed_hyp_12 : IsClosed (⇑g ⁻¹' (↑(idealIdealDef_14 T.boundary J).support : Set ↥T.scheme)) :=
    h_closed_hyp_14.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
        (J.image (schemeDef_28 T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, h_step_hyp_24974, hmaps⟩, h_mem_hyp_3912⟩
      exact ⟨C, h_step_hyp_24974, hmaps h_mem_hyp_3912⟩
    · rintro ⟨C, h_step_hyp_24974, h_step_hyp_36306⟩
      obtain ⟨C', h_step_hyp_10680, h_mem_hyp_3912, hgen⟩ :=
        schemes_curves_exists_of_scheme_lem_32 T hT Y k' q g hT' J C (h𝒞 h_step_hyp_24974) y h_step_hyp_36306
      obtain ⟨C₀, h_step_hyp_17582, h_step_hyp_55024, h_step_hyp_30938⟩ :=
        schemes_curves_exists_of_scheme_lem_30 T hT Y k' q g hT' J C' h_step_hyp_10680
      obtain ⟨val_fld_48, h_step_hyp_30254⟩ := SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8
        ((supp_iff_of_scheme_lem T Y k' q g J C').mp h_step_hyp_10680) h_closed_hyp_12
      obtain ⟨ξ, hξ⟩ := SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8
        ((supp_iff_of_ideal_scheme_lem_4 T.boundary J C).mp (h𝒞 h_step_hyp_24974)) h_closed_hyp_14
      obtain ⟨h_poly_hyp_58, h_step_hyp_19986⟩ := SchemesCurvesNs172.schemes_curves_prop_of_closed_scheme_lem_8
        ((supp_iff_of_ideal_scheme_lem_4 T.boundary J C₀).mp h_step_hyp_17582) h_closed_hyp_14
      have h1 : g val_fld_48 = ξ := hgen val_fld_48 ξ h_step_hyp_30254 hξ
      have h2 : g val_fld_48 = h_poly_hyp_58 := h_step_hyp_30938 val_fld_48 h_poly_hyp_58 h_step_hyp_30254 h_step_hyp_19986
      have h_step_hyp_57360 : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have h_step_hyp_8842 : closure ({h_poly_hyp_58} : Set ↥T.scheme) = C₀ := h_step_hyp_19986
      have h3 : C₀ = C := by rw [← h_step_hyp_8842, ← h_step_hyp_57360, ← h1, ← h2]
      refine ⟨C', ⟨h_step_hyp_10680, C, h_step_hyp_24974, ?_⟩, h_mem_hyp_3912⟩
      rw [← h3]
      exact h_step_hyp_55024
  have hqc := schemes_curves_prop_of_closed_scheme_lem_10
    (idealSchemeDef_62 (idealIdealDef_14 T.boundary J) (⋃₀ 𝒞) complex_analytic_eq_lem_858).ι
    (idealIdealDef_14 T.boundary J).subschemeι hns
  obtain ⟨h', det_exists_lem_30⟩ := scheme_eq_of_ideal_lem_16 g (idealIdealDef_14 T.boundary J)
    (idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary (J.image (schemeDef_28 T Y k' q g)))
    (schemes_curves_eq_of_scheme_lem_362 T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
        (J.image (schemeDef_28 T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU complex_analytic_eq_lem_858 hqc
  exact ⟨h', det_exists_lem_30⟩

def IsSchemesCurvesIffPred40 (T : SchemesCurvesNs932.{u}) : Prop :=
  ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem schemes_curves_eq_lem_2418 (T : SchemesCurvesNs932.{u}) :
    IsSchemesCurvesIffPred40 T ↔
      ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end SchemesCurvesNs936

end
