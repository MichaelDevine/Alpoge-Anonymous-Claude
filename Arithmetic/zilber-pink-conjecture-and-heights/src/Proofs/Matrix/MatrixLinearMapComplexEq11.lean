import Proofs.Convex.ConvexDerivationMvpoly
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.MatrixLinearMapNs
open Matrix aux_sym_298 aux_sym_298.aux_sym_9507 aux_sym_298.MatrixDetNs28 W

theorem aux_eq_lem_15609 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {D : AuxStruct54} (c : AuxStruct68 D) : aux_decl_190 D = c.N := by
  let R := linearMapComplexDef_32 D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (aux_sym_4368 (aux_sym_1307 c v)).2, ← (aux_sym_4368 (aux_sym_1307 c w)).2]
    exact congrArg _ e)
  have aux_sym_5923 : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (aux_sym_4368 (aux_sym_1307 c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := MatrixDetNs28.aux_decl_369 c hc ce (Lie.aux_sym_6817 D.L D.y₀ b)
    exact ⟨w, by show linearMapComplexDef_32 _ (c.B *ᵥ w) = b; rw [hw, eq_of_complex_lem_754 (complex_eq_lem_679 hb), Lie.aux_sym_6817, aux_eq_lem_7149]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [aux_sym_5923, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem aux_sym_2103 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1771 : auxDef_11976) : complexDef_243 := by
  intro D
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have hN := aux_eq_lem_15609 hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => eq_of_complex_lem_754 (aux_sym_1307 c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => MatrixDetNs28.aux_decl_369 c hc ce (β i)
  have h_step_2207 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((h_step_2207 v).symm.trans (congrArg _ e)).trans (h_step_2207 v'))) (by simp [hN])).toContinuousLinearEquiv
  have h_step_47021 : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := h_step_2207
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v aux_sym_6589 => by
    rw [← (c.bij.2 _ (c.bij.1 _ aux_sym_6589).1).2.2, (c.bij.1 _ aux_sym_6589).2, h_step_47021]
  have hO : aux_sym_1797 D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (h_step_47021 v).symm))]
    exact (c.bij.2 y hy).1, fun aux_sym_6589 => ⟨_, (c.bij.1 _ aux_sym_6589).1, e1 v aux_sym_6589⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.aux_sym_5420.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v aux_sym_6589 => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.aux_sym_5420.2, fun y hy => ?_⟩
  · rw [aux_sym_283, ← e1 v aux_sym_6589]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ aux_sym_6589).1
  · rw [← h_step_47021, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end aux_sym_6671.aux_sym_7188.MatrixLinearMapNs
