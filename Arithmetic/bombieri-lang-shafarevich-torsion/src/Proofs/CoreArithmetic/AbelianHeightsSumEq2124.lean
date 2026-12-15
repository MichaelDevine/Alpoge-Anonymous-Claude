module

public import Proofs.SchemesCurves.AbelianHeightsDiffMatrixEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private theorem sum_eq_lem_2124 {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (a J : Fin n → K) (w : Fin n → W) (ω : W)
    (hw : ∀ k, w k = J k • ω) (hsum : ∑ k, a k * J k = 1) : ω = ∑ k, a k • w k := by
  simp_rw [hw, smul_smul, ← Finset.sum_smul, hsum, one_smul]

theorem core_arithmetic_eq_lem_6126 : IsSchemesCurvesEqPred228 := by
  intro h_step_hyp_20774 g
  obtain ⟨M₀, h_step_hyp_8892, h⟩ := h_step_hyp_20774 g
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm b => ?_⟩
  obtain ⟨n, a, J, I, hk, hsum⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm b
  exact ⟨n, a, I, fun k => (hk k).1,
    sum_eq_lem_2124 a J _ _ (fun k => (hk k).2.2) hsum⟩

end Arithmetic2.AbelianHeights
