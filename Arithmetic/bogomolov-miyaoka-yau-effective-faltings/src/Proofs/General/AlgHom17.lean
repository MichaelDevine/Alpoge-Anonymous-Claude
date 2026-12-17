import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_19238 : auxDef_2906 := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.aux_sym_277 F).aux_eq_lem_12895 hP
  have h_step_18726 : (Q.aux_sym_277 F).aux_sym_350 ≠ 0 := (Q.aux_sym_277 F).aux_ne_zero_lem_266 hP
  obtain ⟨z, h_step_4499⟩ : ∃ z, z = (Q.aux_sym_277 F).aux_sym_350 := ⟨_, rfl⟩
  rw [← h_step_4499] at hz h_step_18726
  have h_step_26774 : ∀ a : F, a ∈ (Q.aux_sym_277 F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have h_step_34386 : ∀ a : F, a ≠ 0 → (Q.aux_sym_277 F).aux_sym_61 a = 0 → Q.aux_sym_61 (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.aux_sym_277 F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.aux_sym_277 F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.aux_sym_277 F).aux_eq_lem_15486 hM ha]; omega))
    have g1 := ((hR k E Q _).mp (h_step_26774 a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (h_step_26774 _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.aux_eq_lem_15486 hM ha'] at g2
    omega
  have h_step_18620 : 0 ≤ Q.aux_sym_61 (algebraMap F E z) := by
    have h1 : z ∈ (Q.aux_sym_277 F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (h_step_26774 z h1)).resolve_left ((map_ne_zero _).mpr h_step_18726)
  have hfu : f = z ^ ((Q.aux_sym_277 F).aux_sym_61 f) * (f * z ^ (-(Q.aux_sym_277 F).aux_sym_61 f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ h_step_18726, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.aux_sym_277 F).aux_sym_61 f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ h_step_18726)
  have aux_sym_1189 : (Q.aux_sym_277 F).aux_sym_61 (f * z ^ (-(Q.aux_sym_277 F).aux_sym_61 f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ h_step_18726), (Q.aux_sym_277 F).aux_eq_lem_11419 hM h_step_18726, hz]
    ring
  have h_step_4308 := h_step_34386 _ hu0 aux_sym_1189
  unfold aux_sym_9762.aux_sym_5212
  rw [← h_step_4499, Int.toNat_of_nonneg h_step_18620]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr h_step_18726)) ((map_ne_zero _).mpr hu0),
    Q.aux_eq_lem_11419 hM ((map_ne_zero _).mpr h_step_18726), h_step_4308]
  ring

end aux_sym_5167.AuxNs6291
