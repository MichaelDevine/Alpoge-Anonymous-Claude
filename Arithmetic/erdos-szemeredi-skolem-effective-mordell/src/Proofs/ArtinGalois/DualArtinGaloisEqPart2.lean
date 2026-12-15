module
public import Proofs.CoreArithmetic.DualCoreArithmeticExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs170
open NumberField
open scoped NNReal

public theorem artin_galois_eq_lem_4036 : IsCoreArithmeticExistsPred152 := by
  intro h_step_hyp_6240 primeDef_116 L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g s v T S core_arithmetic_eq_lem_15176 hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 F).injective
  obtain ⟨hfin, mvpoly_poly_ideal_exists_lem_42⟩ := primeDef_116 L K F a ψ polynomial_rings_eq_lem_148
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* ArtinGaloisStruct462 := algebraMap L₁ ArtinGaloisStruct462
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, h_step_hyp_19728⟩ := mvpoly_poly_ideal_exists_lem_42 L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, h_closed_hyp_6, hψ₁, h_step_hyp_5544⟩ := h_step_hyp_19728 K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [h_step_hyp_5544]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set ArtinGaloisStruct462) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have h_step_hyp_26376 : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : LinearRecurrenceNs4 L₁ T₁ := (h_step_hyp_6240 L₁ K₁ F a₁ ψ₁ h_closed_hyp_6 g 0 T₁).1.mpr (by rw [h_step_hyp_26376]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let wittSumDef_2 := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap ArtinGaloisStruct462 F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (wittSumDef_2 k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨CoreArithmeticNs1442, π, h_step_hyp_45194, hπ, -, -, zmodDef_48⟩ := core_arithmetic_eq_lem_15176.level G
  have h_step_hyp_48228 : ∀ c : L₁, f c ∈ CoreArithmeticNs1442 := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem CoreArithmeticNs1442 _ (h_step_hyp_45194 (by simp [G]))
  have h_step_hyp_54558 : ∀ y : K₁, ψ₁ y ∈ CoreArithmeticNs1442 := by
    let P : IntermediateField L₁ K₁ := (CoreArithmeticNs1442.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ CoreArithmeticNs1442
      rw [← RingHom.comp_apply, h_closed_hyp_6.1]
      exact h_step_hyp_48228 c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_step_hyp_45194 (by simp [G])
    intro y
    rw [← wittSumDef_2.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (wittSumDef_2.repr y k).2) (h_step_hyp_45194 (by simp [G]))
  let L' : IntermediateField ℚ ArtinGaloisStruct462 := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have h_le_hyp_6964 : L₁ ≤ L' := le_sup_left
  have h_mem_hyp_1334 : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have h_step_hyp_8170 : ∀ c : L', algebraMap ArtinGaloisStruct462 F (c : ArtinGaloisStruct462) ∈ CoreArithmeticNs1442 := by
    let Q : IntermediateField ℚ ArtinGaloisStruct462 := (CoreArithmeticNs1442.comap (algebraMap ArtinGaloisStruct462 F)).toIntermediateField fun r => by
      show algebraMap ArtinGaloisStruct462 F (algebraMap ℚ ArtinGaloisStruct462 r) ∈ CoreArithmeticNs1442
      rw [eq_ratCast (algebraMap ℚ ArtinGaloisStruct462) r, map_ratCast]
      exact SubfieldClass.ratCast_mem CoreArithmeticNs1442 r
    have hQ : L' ≤ Q := sup_le (fun c hc => h_step_hyp_48228 ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => h_le_hyp_6964 (hra ⟨x, rfl⟩)
  let a' : L' →+* ArtinGaloisStruct462 := algebraMap L' ArtinGaloisStruct462
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, core_arithmetic_eq_lem_7230⟩ := mvpoly_poly_ideal_exists_lem_42 L' b a' hab
  obtain ⟨ψ', h_step_hyp_48136, h_step_hyp_60018, hrange⟩ := core_arithmetic_eq_lem_7230 K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    h_step_hyp_48136, h_step_hyp_60018, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set ArtinGaloisStruct462) ⊆ Set.range a' from fun c hc => ⟨⟨c, h_le_hyp_6964 hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ CoreArithmeticNs1442 := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact h_step_hyp_54558 _
      · exact h_step_hyp_8170 c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := zmodDef_48 _ hx h0
      refine ⟨⟨π, h_mem_hyp_1334⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end ArtinGaloisNs170
end Arithmetic2.AbelianHeights.Dual
