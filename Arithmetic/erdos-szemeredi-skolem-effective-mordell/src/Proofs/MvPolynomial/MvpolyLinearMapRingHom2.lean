import Proofs.Matrix.MatrixAlgHomComplexEq

namespace aux_sym_5167.aux_sym_6953.Dual

theorem aux_lem_10260 : auxDef_6060 := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' h_step_42058 hτ' hT σ z w hzw
  have t := AuxNs5336.tor hM hE hτ
  have t' := AuxNs5336.tor hM' h_step_42058 hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap aux_sym_7787 ℂ) = algebraMap aux_sym_7787 ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, aux_sym_8036, hp⟩ := t.aux_sym_8186 t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (AuxNs5336.iff_of_matrix_complex_lem_3 _).2 (hT z fun j => (AuxNs5336.iff_of_matrix_complex_lem_3 _).1 (hz j))) w
  choose κ hκ using hzw
  have aux_sym_6518 : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := aux_sym_1701.AuxNs4086.mvpoly_finsupp_ne_zero_of_ring_hom_lem (ι := fun _ : J => aux_sym_10374 g M) (algebraMap aux_sym_7787 ℂ) aux_sym_6518 d
  beta_reduce at aux_sym_8036 hp
  obtain ⟨aux_sym_7755, hcz⟩ := hp z
  obtain ⟨aux_sym_4323, h_step_19795⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap aux_sym_7787 ℂ) (fun s => aux_sym_3667 M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap aux_sym_7787 ℂ) (fun s => aux_sym_3667 M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap aux_sym_7787 ℂ)
      (fun s : (Σ _ : J, aux_sym_10374 g M) => aux_sym_3667 M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap aux_sym_7787 ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have h_step_40798 : σ aux_sym_7755 ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply aux_sym_8036
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ aux_sym_7755)⁻¹ * (s * aux_sym_4323), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun h_step_19795 k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end aux_sym_5167.aux_sym_6953.Dual
