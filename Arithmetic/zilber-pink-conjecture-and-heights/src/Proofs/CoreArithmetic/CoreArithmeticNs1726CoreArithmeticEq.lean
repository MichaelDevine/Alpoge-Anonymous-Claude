import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.CoreArithmeticNs1726
open Matrix ComplexAnalyticNs6 ComplexAnalyticNs6.WittSubspaceNs1056 ComplexAnalyticNs6.ComplexAnalyticNs104 W

theorem core_arithmetic_eq_lem_24248 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) : deriv_eq_zero_lem D = c.N := by
  let R := coreArithmeticDef_1744 D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (core_arithmetic_mem_lem_522 (matrix_linear_eq_zero_lem_130 c v)).2, ← (core_arithmetic_mem_lem_522 (matrix_linear_eq_zero_lem_130 c w)).2]
    exact congrArg _ e)
  have polynomial_rings_eq_lem_3886 : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (core_arithmetic_mem_lem_522 (matrix_linear_eq_zero_lem_130 c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b)
    exact ⟨w, by show coreArithmeticDef_1744 _ (c.B *ᵥ w) = b; rw [hw, core_arithmetic_eq_lem_17600 (core_arithmetic_eq_lem_22798 hb), Lie.IsMvpolyPolyMvpolyLePred2, core_arithmetic_eq_lem_11126]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [polynomial_rings_eq_lem_3886, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem polynomial_rings_prop_lem_342 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (matrix_linear_le_lem_368 : IsDiffExistsPred10) : IsMvpolyPolyValIffPred2 := by
  intro D
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have hN := core_arithmetic_eq_lem_24248 hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => core_arithmetic_eq_lem_17600 (matrix_linear_eq_zero_lem_130 c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce (β i)
  have h_mem_hyp_196 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((h_mem_hyp_196 v).symm.trans (congrArg _ e)).trans (h_mem_hyp_196 v'))) (by simp [hN])).toContinuousLinearEquiv
  have h_step_hyp_53110 : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := h_mem_hyp_196
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v core_arithmetic_eq_lem_15176 => by
    rw [← (c.bij.2 _ (c.bij.1 _ core_arithmetic_eq_lem_15176).1).2.2, (c.bij.1 _ core_arithmetic_eq_lem_15176).2, h_step_hyp_53110]
  have hO : towerBound D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (h_step_hyp_53110 v).symm))]
    exact (c.bij.2 y hy).1, fun core_arithmetic_eq_lem_15176 => ⟨_, (c.bij.1 _ core_arithmetic_eq_lem_15176).1, e1 v core_arithmetic_eq_lem_15176⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.matrix_linear_eq_lem_6810.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v core_arithmetic_eq_lem_15176 => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.matrix_linear_eq_lem_6810.2, fun y hy => ?_⟩
  · rw [IsConvexMeasureExistsPred2, ← e1 v core_arithmetic_eq_lem_15176]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ core_arithmetic_eq_lem_15176).1
  · rw [← h_step_hyp_53110, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end PureShimura.PolynomialRingsNs1568.CoreArithmeticNs1726
