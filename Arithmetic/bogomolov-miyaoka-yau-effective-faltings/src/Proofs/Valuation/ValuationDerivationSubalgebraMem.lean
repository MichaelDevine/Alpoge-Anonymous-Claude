module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyIff10
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe8
public import Proofs.Valuation.ValuationDerivationMvpolyEq6
public import Proofs.Valuation.ValuationDerivationNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

theorem derivation_mem_of_subalgebra_lem {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, h_step_508, hR, hB, hBe, h_step_47838, hunit, hAB⟩ :=
    intermediate_field_valuation_iff_lem A hA hK h
  have h_step_30675 : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, h_step_27621, h_step_49406⟩ :=
    derivation_aeval_le_of_intermediate_field_lem _ T hT q hq v R B e hR h_step_30675 hBe h_step_47838
  obtain ⟨h1, h2⟩ :=
    ne_zero_of_valuation_derivation_lem_9 v R B h_step_30675 h_step_47838 (fun b hb => (hB b).mp hb) hunit d hdR h_step_27621
      h_step_508 h_step_49406
  obtain ⟨δ, h_step_49986, h_step_12524⟩ := derivation_ne_zero_of_valuation_lem v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (h_step_47838 a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (h_step_49986 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (h_step_12524 s hs0 hvs')

end AuxNs3019.AuxNs4389
