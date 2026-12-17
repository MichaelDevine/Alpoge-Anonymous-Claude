import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq25

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3602
open Set
theorem aux_sym_4311 (aux_sym_8814 : aux_sym_9017.auxDef_11301) : aux_sym_9017.ringHomAlgHomOptionDef := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ aux_sym_3939 aux_sym_4889 _ U N ⟨σ, aux_sym_7635, aux_sym_4725, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, aux_sym_6281⟩ β κ _ _ _ _ s y aux_sym_7758 tb
  obtain ⟨Ω, L, S, h_step_34747, iL, aux_sym_6936, h_step_6630, h_step_33504, h_step_16712, h_step_30192, h_step_1488, aux_sym_3055, aux_sym_2416, h_step_10204, h_step_31166, h_step_41869, aux_sym_9490, aux_sym_4648, O, φ, t, ξ, aux_sym_444, j, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, h_step_16774⟩ :=
    intermediate_field_mvpoly_ne_zero_lem (aux_sym_9430 aux_sym_3939 ty.fg) aux_sym_4889 ty.tb aux_sym_7758 tb τ ty.const ((aux_sym_8814.1 k F ty.fg σ z D ty.toAuxStruct153).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, h_step_34747, iL, aux_sym_6936, aux_sym_7635, aux_sym_4725, h_step_6630, h_step_33504, h_step_16712, h_step_30192, h_step_1488, aux_sym_3055, aux_sym_2416, h_step_10204, h_step_31166, h_step_41869, aux_sym_9490, aux_sym_4648, O, φ, t, z, ξ, aux_sym_444, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, aux_sym_10106⟩, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := aux_decl_44 ω (MvPowerSeries.coeff γ₀ f) (aux_sym_4509 τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [aux_decl_349, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.aux_sym_1508, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, aux_sym_6281⟩⟩
  exact h_step_16774 U _ _ n u c hU m
end aux_sym_9017.AuxNs3602
