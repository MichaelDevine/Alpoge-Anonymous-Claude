module
public import Proofs.Weierstrass.WeierstrassComplexEq
public import Proofs.Matrix.MatrixComplex14
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix

@[expose] public section

namespace AuxNs3019

theorem aux_sym_9053 {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (aux_sym_4971 W)) : weierstrassRingHomComplexDef_3 W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, h_step_6662⟩ := complex_ne_zero_lem_38 L
  have hα' : ∀ ω ∈ (linIndepComplexDef_8 τ μ hμ).lattice, α * ω ∈ (linIndepComplexDef_8 τ μ hμ).lattice := by
    rw [← h_step_6662]
    exact hα
  have hint : IsIntegral ℤ (aux_sym_10519 τ) :=
    of_complex_lem_404 hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (aux_sym_4971 W) = aux_sym_10519 τ := by
    rw [← eq_of_weierstrass_complex_lem hL hμ h_step_6662, aux_sym_4971, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end AuxNs3019
