import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem artin_galois_eq_lem_6182 : IsArtinGaloisEqPred946 := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j h_step_hyp_29518 hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨CoreArithmeticNs646, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (hdiff L E p).2.2 m CoreArithmeticNs646
  have artin_galois_exists_of_submodule_matrix_lem : mvpolyPolyMvpolyDef CoreArithmeticNs646 τ = 1 := by
    unfold mvpolyPolyMvpolyDef
    rw [show (Matrix.of fun a i => CoreArithmeticNs646 a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => wedgeD L p τ) = 1 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 (fun _ => τ)]; simp [artin_galois_exists_of_submodule_matrix_lem]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => wedgeD L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => wedgeD L p (z a e)) = fun e => j a e • wedgeD L p τ from funext (h_step_hyp_29518 a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [power_2, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have h_eq_hyp_7658 := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at h_eq_hyp_7658
  simp only [hjm, Finset.prod_mul_distrib]
  rw [h_eq_hyp_7658, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end Arithmetic2.ArtinGaloisNs2112
