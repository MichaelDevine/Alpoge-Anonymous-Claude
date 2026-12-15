import Proofs.CoreArithmetic.CoreArithmeticNs3110ConvexMeasureEq

namespace Arithmetic2.AbelianHeights.Dual

theorem polynomial_rings_eq_lem_2244 : IsCoreArithmeticEqPred1284 := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' h_exp_le_hyp_114 hτ' hT σ z w hzw
  have t := CoreArithmeticNs3110.tor hM hE hτ
  have t' := CoreArithmeticNs3110.tor hM' h_exp_le_hyp_114 hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap ArtinGaloisStruct462 ℂ) = algebraMap ArtinGaloisStruct462 ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, coeff_ne_zero_of_val_lem, hp⟩ := t.witt_subspace_eq_of_mvpoly_poly_lem_350 t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (CoreArithmeticNs3110.core_arithmetic_iff_of_matrix_lem_6 _).2 (hT z fun j => (CoreArithmeticNs3110.core_arithmetic_iff_of_matrix_lem_6 _).1 (hz j))) w
  choose κ hκ using hzw
  have inf_place_fld_8 : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := PolynomialRingsNs410.WittSubspaceNs694.mvpoly_poly_weighted_homog_ne_zero_lem_2 (ι := fun _ : J => CoreArithmeticNs3768 g M) (algebraMap ArtinGaloisStruct462 ℂ) inf_place_fld_8 d
  beta_reduce at coeff_ne_zero_of_val_lem hp
  obtain ⟨submoduleDef_248, hcz⟩ := hp z
  obtain ⟨mvpolyPolyDef_574, h_step_hyp_22396⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap ArtinGaloisStruct462 ℂ) (fun s => matrixDef_362 M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap ArtinGaloisStruct462 ℂ) (fun s => matrixDef_362 M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap ArtinGaloisStruct462 ℂ)
      (fun s : (Σ _ : J, CoreArithmeticNs3768 g M) => matrixDef_362 M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap ArtinGaloisStruct462 ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have h_ne_zero_hyp_1480 : σ submoduleDef_248 ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply coeff_ne_zero_of_val_lem
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ submoduleDef_248)⁻¹ * (s * mvpolyPolyDef_574), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun h_step_hyp_22396 k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end Arithmetic2.AbelianHeights.Dual
