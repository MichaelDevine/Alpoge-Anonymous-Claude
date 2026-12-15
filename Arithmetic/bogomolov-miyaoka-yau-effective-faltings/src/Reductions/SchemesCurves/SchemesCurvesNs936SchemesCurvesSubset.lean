import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_subset_of_closed_irred_lem {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have h_mem_hyp_4026 : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [h_step_hyp_60652]
    exact Finset.mem_filter
  have h_closed_hyp_58 : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, h_closed_hyp_58.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have h_subset_hyp_110 : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, h_sum_hyp_338, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (h_subset_hyp_110.trans ?_)
          intro z hz
          obtain ⟨k, hk, matrix_linear_eq_lem_8390⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), matrix_linear_eq_lem_8390⟩)
    obtain ⟨k, h_mem_hyp_2636, rfl⟩ := Finset.mem_image.mp h_sum_hyp_338
    have h_step_hyp_19120 : k ∈ S := ((h_mem_hyp_4026 k).mp h_mem_hyp_2636).1
    have h_step_hyp_62032 : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, h_step_hyp_19120, hz⟩
    exact ((h_mem_hyp_4026 k).mp h_mem_hyp_2636).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, h_step_hyp_19120⟩) hCs h_step_hyp_62032))
  · rintro z ⟨h_mem_hyp_2126, h_mem_hyp_1534⟩
    rw [hA'] at h_mem_hyp_1534
    obtain ⟨k, h_step_hyp_19120, matrix_linear_eq_lem_8390⟩ := Set.mem_iUnion₂.mp h_mem_hyp_1534
    by_cases hk : (k : Set α) ⊆ C
    · exact hk matrix_linear_eq_lem_8390
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (h_mem_hyp_4026 k).mpr ⟨h_step_hyp_19120, hk⟩, matrix_linear_eq_lem_8390⟩) h_mem_hyp_2126

theorem schemes_curves_mem_lem_46 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem schemes_curves_mem_of_ideal_supp_lem_12 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : SchemesCurvesNs742 π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.core_arithmetic_prop_of_inj_lem Z.support.compl
  rw [supp_scheme_eq_of_ideal_lem Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.schemes_curves_prop_of_ideal_scheme_lem_276
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have h_step_hyp_30254 : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    schemes_curves_mem_lem_46 (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ h_step_hyp_30254 y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem schemes_curves_eq_of_ideal_supp_lem_12 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : SchemesCurvesNs742 π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.core_arithmetic_prop_of_inj_lem Z.support.compl
  rw [supp_scheme_eq_of_ideal_lem Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.schemes_curves_prop_of_ideal_scheme_lem_276
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem supp_prop_of_ideal_lem_2 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (idealIdealSchemeDef_24 π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have h_mem_hyp_2002 : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at h_mem_hyp_2002
  exact hy h_mem_hyp_2002

theorem supp_exists_of_ideal_scheme_lem :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.schemesCurvesDef_52) →
        SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              SchemesCurvesNs172 C' (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (idealIdealSchemeDef_24 π Z).support ∧
                SchemesCurvesNs172 C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z h_step_hyp_13756 h_step_hyp_44808 X' π hπ D h_step_hyp_33726 C' hC'
  have h_step_hyp_35112 : AlgebraicGeometry.IsNoetherian T.scheme := hT.schemes_curves_eq_lem_40
  have h_step_hyp_4178 : AlgebraicGeometry.IsNoetherian X' := schemes_curves_prop_of_ideal_scheme_lem_56 hπ
  have h_step_hyp_14200 : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have h_step_hyp_37354 : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨h_irred_hyp_46, h_subset_hyp_64, h_step_hyp_18444⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have h_closed_hyp_14 : IsClosed (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') :=
    (idealIdealSchemeDef_4 π Z D).support.2
  have h_step_hyp_30506 : (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    supp_eq_of_ideal_scheme_lem_36 π Z D
  have h_closed_hyp_134 : IsClosed C' := by
    have h1 : closure C' = C' :=
      h_step_hyp_18444 (closure C') h_irred_hyp_46.closure subset_closure
        (h_closed_hyp_14.closure_subset_iff.mpr h_subset_hyp_64)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober h_irred_hyp_46 h_closed_hyp_134
  have h_step_hyp_47906 : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, h_step_hyp_26792, h_step_hyp_19804, h_step_hyp_58366⟩ :=
    schemes_curves_subset_of_closed_irred_lem (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X')
      h_closed_hyp_14 C' h_irred_hyp_46 h_subset_hyp_64 h_step_hyp_18444
  obtain ⟨w, h_ideal_mem_hyp_32, h_step_hyp_60128⟩ := h_step_hyp_19804
  have h_step_hyp_3576 : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← h_step_hyp_30506]; exact h_step_hyp_60128
  obtain ⟨a, h_mem_hyp_1278, h_le_hyp_12114⟩ := mem_closure_iff.mp h_step_hyp_3576 O h_step_hyp_26792 h_ideal_mem_hyp_32
  have h_le_hyp_8864 : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := h_le_hyp_12114
  have haS : a ∈ (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') := by
    rw [h_step_hyp_30506]
    exact subset_closure h_le_hyp_12114
  have h_mem_hyp_1802 : a ∈ C' := h_step_hyp_58366 ⟨h_mem_hyp_1278, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have h_subset_hyp_164 : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := h_le_hyp_8864.2
  have h_mem_hyp_2388 : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [h_step_hyp_47906]; exact h_mem_hyp_1802
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen h_subset_hyp_164
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have h_supp_eq_hyp_2 : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := h_mem_hyp_2388
  have h_mem_hyp_1136 : η' ∈ (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') := by
    refine h_subset_hyp_64 ?_
    rw [← h_step_hyp_47906]
    exact subset_closure rfl
  have h_supp_mem_hyp_4 : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← h_step_hyp_30506]; exact h_mem_hyp_1136
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have h_step_hyp_45642 : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have h_subset_hyp_152 : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_supp_mem_hyp_4) D.support.2
  have h_step_hyp_22746 : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ h_step_hyp_52392 h_step_hyp_50374 h_le_hyp_2430
    obtain ⟨ξ, h_step_hyp_16422⟩ := QuasiSober.sober h_step_hyp_52392.closure isClosed_closure
    have h_step_hyp_56478 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := h_step_hyp_16422
    have h_mem_hyp_1090 : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← h_step_hyp_56478]; exact subset_closure rfl
      exact (closure_minimal h_le_hyp_2430 D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [h_step_hyp_56478]
      exact subset_closure (h_step_hyp_50374 (subset_closure rfl))
    have h_mem_hyp_1574 : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact h_supp_eq_hyp_2 ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      schemes_curves_mem_of_ideal_supp_lem_12 π Z hπ ξ h_mem_hyp_1574 η' h_supp_eq_hyp_2 hspec
    have h_step_hyp_8388 : (⇑π.base) x = ξ := hx1
    have h_step_hyp_59856 : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [h_step_hyp_8388]
      exact ⟨h_mem_hyp_1090, h_mem_hyp_1574⟩
    have hxS : x ∈ (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') := by
      rw [h_step_hyp_30506]
      exact subset_closure h_step_hyp_59856
    have h_step_hyp_30372 : closure ({x} : Set ↥X') ⊆ (↑(idealIdealSchemeDef_4 π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) h_closed_hyp_14
    have h_step_hyp_51202 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← h_step_hyp_47906]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      h_step_hyp_18444 (closure ({x} : Set ↥X')) isIrreducible_singleton.closure h_step_hyp_51202 h_step_hyp_30372
    have h_mem_hyp_1372 : x ∈ closure ({η'} : Set ↥X') := by
      rw [h_step_hyp_47906, ← heq]
      exact subset_closure rfl
    have h_step_hyp_6472 : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, h_mem_hyp_1372, rfl⟩
    rw [Set.image_singleton] at h_step_hyp_6472
    have h_mem_hyp_1594 : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← h_step_hyp_8388]; exact h_step_hyp_6472
    refine Set.Subset.antisymm ?_ h_step_hyp_50374
    refine subset_trans subset_closure ?_
    rw [← h_step_hyp_56478]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_1594) isClosed_closure
  have hcomp : SchemesCurvesNs172 (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨h_step_hyp_45642, h_subset_hyp_152, h_step_hyp_22746⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), h_step_hyp_47906.symm,
    supp_prop_of_ideal_lem_2 π Z η' h_supp_eq_hyp_2, hcomp, ?_, rfl⟩
  intro hsub
  exact h_supp_eq_hyp_2 (hsub (subset_closure rfl))

end SchemesCurvesNs936

end
