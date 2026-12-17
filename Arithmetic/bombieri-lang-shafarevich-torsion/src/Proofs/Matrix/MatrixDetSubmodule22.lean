import Proofs.Polynomial.PolyMatrixSubmodule6
import Proofs.Matrix.MatrixSubmoduleLinearMapEq8
set_option autoImplicit false

open Filter Topology aux_sym_4033 aux_sym_4033.aux_sym_8701
open Matrix hiding vec
open scoped InnerProductSpace

namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_26087 : matrixDetSubmoduleDef_5 → matrixDetComplexDef_23 → complexAnalyticDef := by
  intro gp aux_sym_4711 B _ _ _ n r O θ 𝓗 h p Φ t₀ x aux_sym_5420 m hx pos
  obtain ⟨C, A, Y, C0, -, aux_sym_6754, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, aux_sym_4253, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := aux_sym_5420.differentiableAt.isBigO_sub.exists_nonneg
  have aux_sym_8639 : ∀ β : Fin r → ℂ, aux_sym_1914 β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine aux_sym_4711 p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (aux_sym_2246.aux_sym_5950 aux_sym_5420 (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (aux_sym_2246.aux_sym_9570 _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) aux_sym_6754).trans (one_mulVec _))
  · filter_upwards [aux_sym_5420.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      aux_sym_2246.aux_sym_373 g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := aux_sym_4253.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [aux_sym_2246.aux_sym_9261 (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), aux_sym_8639, aux_sym_8639, aux_sym_8639, aux_sym_8639, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end aux_sym_7646.aux_sym_8701
