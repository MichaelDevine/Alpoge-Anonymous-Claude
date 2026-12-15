module
public import Proofs.MatrixLinear.LogCotangentIdealIdeal8
public import Proofs.PolynomialRings.LogCotangentPolynomialRings1392

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent

theorem core_arithmetic_eq_lem_23276 : MatrixLinearNs1984 := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, h_le_hyp_12318, hT₁, hφ₁, hX₁⟩ := X.mvpoly_poly_exists_lem_4 hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, h_le_hyp_10960, hφ, h0, hΛ, hmo⟩ := X₁.polynomial_rings_prop_lem_1392 hF h_le_hyp_12318 hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, h_le_hyp_10960, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end Corollaries.LogCotangent
