import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.NumberField.NumberFieldPolyFinrankLe29
import Proofs.NumberField.NumberFieldMvpolyPolyLt3
import Proofs.NumberField.NumberFieldMvpolyPoly111
import Proofs.WittVector.WittNumberFieldPoly4
import Proofs.NumberField.NumberFieldMvpolyPolyEqZero7
import Proofs.WittVector.WittNumberFieldMvpolyLe11
import Proofs.NumberField.NumberFieldCard3

section

noncomputable section

namespace aux_sym_4781.AuxNs4956


theorem aux_lem_21518 : aux_sym_5167.cardDef_132 auxDef_10304 := by
  refine ⟨aux_le_lem_1225, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk aux_sym_1930 hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ aux_sym_5952 hz hρ hu hM h_step_19980
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := poly_exists_of_number_field_finrank_lem F d hF
  obtain ⟨Nf, h_step_52726, h_step_26207, h_step_53245⟩ := mvpoly_norm_le_of_number_field_lem hT
  have hQ : (0 : ℝ) < ((Q + 1) * auxDef_10304 k : ℕ) := by
    have : 0 < auxDef_10304 k := by
      unfold auxDef_10304 auxDef_2466; positivity
    positivity
  obtain ⟨ρ', h_step_46014, h_step_14722, h_step_28712⟩ :=
    aux_lem_32476 hT k ρ (J / ((Q + 1) * auxDef_10304 k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_step_45300, hkp, h_step_17180⟩ := prime_lt_of_number_field_mvpoly_lem F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk aux_sym_1930 hnk h_step_52726 h_step_26207 h_step_53245 h_step_46014 h_step_14722 h_step_28712 hC hJ₀ aux_sym_5952 hz hρ hu
    hM h_step_19980
  have h_step_3224 : ¬ (p : ℤ) ∣ Δ := fun h => h_step_45300 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := witt_ring_hom_eq_of_number_field_lem hT p h_step_3224
  refine ⟨p, hp, σ, fun h => h_step_45300 (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    of_witt_number_field_lem_3 hT h_step_53245 (fun i => (hρ i).1) h_step_28712 h_step_3224 hσ h_step_17180⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (aux_le_lem_1225 k) |>.trans_lt hkp

end aux_sym_4781.AuxNs4956
