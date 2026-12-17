module
public import Proofs.NumberField.NumberFieldValuationRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs632
open NumberField
open scoped NNReal

public theorem aux_lem_13006 : numberFieldValuationRingHomDef_2 := by
  intro h_step_5444 aux_sym_4697 L K F _ _ _ _ _ _ a ψ aux_sym_446 g s v T S aux_sym_6589 hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 F).injective
  obtain ⟨hfin, aux_sym_10764⟩ := aux_sym_4697 L K F a ψ aux_sym_446
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* aux_sym_7787 := algebraMap L₁ aux_sym_7787
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, h_step_17466⟩ := aux_sym_10764 L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, h_step_2569, hψ₁, h_step_4868⟩ := h_step_17466 K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [h_step_4868]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set aux_sym_7787) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have h_step_23329 : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : AuxNs146 L₁ T₁ := (h_step_5444 L₁ K₁ F a₁ ψ₁ h_step_2569 g 0 T₁).1.mpr (by rw [h_step_23329]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let aux_sym_9925 := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap aux_sym_7787 F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (aux_sym_9925 k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨aux_sym_3673, π, h_step_39906, hπ, -, -, aux_sym_1515⟩ := aux_sym_6589.level G
  have h_step_42664 : ∀ c : L₁, f c ∈ aux_sym_3673 := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem aux_sym_3673 _ (h_step_39906 (by simp [G]))
  have h_step_48315 : ∀ y : K₁, ψ₁ y ∈ aux_sym_3673 := by
    let P : IntermediateField L₁ K₁ := (aux_sym_3673.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ aux_sym_3673
      rw [← RingHom.comp_apply, h_step_2569.1]
      exact h_step_42664 c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_step_39906 (by simp [G])
    intro y
    rw [← aux_sym_9925.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (aux_sym_9925.repr y k).2) (h_step_39906 (by simp [G]))
  let L' : IntermediateField ℚ aux_sym_7787 := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have h_step_25006 : L₁ ≤ L' := le_sup_left
  have h_step_16221 : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have h_step_7178 : ∀ c : L', algebraMap aux_sym_7787 F (c : aux_sym_7787) ∈ aux_sym_3673 := by
    let Q : IntermediateField ℚ aux_sym_7787 := (aux_sym_3673.comap (algebraMap aux_sym_7787 F)).toIntermediateField fun r => by
      show algebraMap aux_sym_7787 F (algebraMap ℚ aux_sym_7787 r) ∈ aux_sym_3673
      rw [eq_ratCast (algebraMap ℚ aux_sym_7787) r, map_ratCast]
      exact SubfieldClass.ratCast_mem aux_sym_3673 r
    have hQ : L' ≤ Q := sup_le (fun c hc => h_step_42664 ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => h_step_25006 (hra ⟨x, rfl⟩)
  let a' : L' →+* aux_sym_7787 := algebraMap L' aux_sym_7787
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, aux_sym_3246⟩ := aux_sym_10764 L' b a' hab
  obtain ⟨ψ', h_step_42591, h_step_53126, hrange⟩ := aux_sym_3246 K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    h_step_42591, h_step_53126, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set aux_sym_7787) ⊆ Set.range a' from fun c hc => ⟨⟨c, h_step_25006 hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ aux_sym_3673 := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact h_step_48315 _
      · exact h_step_7178 c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := aux_sym_1515 _ hx h0
      refine ⟨⟨π, h_step_16221⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end AuxNs632
end aux_sym_5167.aux_sym_6953.Dual
