import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs378SubmoduleMatrixDet
set_option autoImplicit false
noncomputable section
open Arithmetic2 Arithmetic2.V.SchemeSetting
namespace SmoothHypersurfaces

theorem matrix_linear_eq_lem_4466 : WittSubspaceNs904.IsPrimeEqPred → PolynomialRingsStruct350 → MatrixLinearNs2330 := by
  intro matrix_linear_eq_of_mvpoly_poly_lem_12 diff_deriv_eq_lem_12 k K _ _ _ _ p m τ f
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun hτ hf => ⟨fun h0 => ?_, τ, hτ, fun i => ?_⟩, fun O Z ρ hO hF hρ => ?_⟩
  · obtain ⟨δ, hδ⟩ := (diff_deriv_eq_lem_12 k K).2.1 p τ hτ
    obtain ⟨ev, he⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 k K p).2 m δ
    have h1 : (Matrix.of fun a i => δ a (τ i)) = 1 := by
      ext a i
      rw [Matrix.of_apply, hδ]
      by_cases h : a = i <;> simp [Matrix.one_apply, h]
    have h2 : ev (PiTensorProduct.tprod K fun _ => wedgeD k p τ) = 1 :=
      (he fun _ => τ).trans (Finset.prod_eq_one fun e _ => (congrArg Matrix.det h1).trans Matrix.det_one)
    have h_deriv_hyp_28 : WittSubspaceNs904.power_2 k m τ (f * 1) = 0 := h0
    have h3 : ev (WittSubspaceNs904.power_2 k m τ (f * 1)) = 0 := by rw [h_deriv_hyp_28, map_zero]
    rw [WittSubspaceNs904.power_2, map_smul, h2, mul_one, smul_eq_mul, mul_one] at h3
    exact hf h3
  · show WittSubspaceNs904.power_2 k m τ (f * τ i) = τ i • WittSubspaceNs904.power_2 k m τ (f * 1)
    rw [WittSubspaceNs904.power_2, WittSubspaceNs904.power_2, smul_smul, mul_one, mul_comm]
  · obtain ⟨q, z, t, hz, hD, core_arithmetic_eq_lem_15176⟩ := hF
    let E := (Fintype.equivFin (Fin m → Fin p → Fin q)).symm
    have hu : (p.factorial : K)⁻¹ ∈ O := by simpa using hO (p.factorial : k)⁻¹
    refine ⟨_, fun a => f * ∏ e, ((Matrix.of fun a' b => t a' (E a e b)).det * (p.factorial : K)⁻¹),
      fun a e i => z (E a e i), fun a => CombinatoricsGraphNs378.witt_subspace_mem_of_submodule_lem O f ρ _ _ hu hρ fun e => core_arithmetic_eq_lem_15176 _, fun a e i => hz _, ?_⟩
    have h := CombinatoricsGraphNs378.sum_exists_lem_8 (M := KaehlerDifferential k K) (m := m) (exteriorPower.ιMulti K p) (PiTensorProduct.tprod K)
      (fun a => KaehlerDifferential.D k K (τ a)) (fun i => KaehlerDifferential.D k K (z i)) z t
      (fun a => CombinatoricsGraphNs378.omega (τ a) z (t a) fun D => hD D a) f
    exact h.trans (Equiv.sum_comp E _).symm

end SmoothHypersurfaces
