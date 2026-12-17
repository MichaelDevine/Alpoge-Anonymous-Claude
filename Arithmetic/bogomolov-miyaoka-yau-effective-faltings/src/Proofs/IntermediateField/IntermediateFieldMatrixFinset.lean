import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem aux_lem_19805 : auxDef_5857 := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j h_step_26083 hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨aux_sym_1531, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, aux_sym_398⟩ := (hdiff L E p).2.2 m aux_sym_1531
  have aux_sym_2099 : aux_sym_14 aux_sym_1531 τ = 1 := by
    unfold aux_sym_14
    rw [show (Matrix.of fun a i => aux_sym_1531 a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => wedgeD_2 L p τ) = 1 := by
    rw [aux_sym_398 (fun _ => τ)]; simp [aux_sym_2099]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => wedgeD_2 L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => wedgeD_2 L p (z a e)) = fun e => j a e • wedgeD_2 L p τ from funext (h_step_26083 a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [aux_decl_196, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have h_step_43909 := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at h_step_43909
  simp only [hjm, Finset.prod_mul_distrib]
  rw [h_step_43909, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end aux_sym_5167.AuxNs4562
