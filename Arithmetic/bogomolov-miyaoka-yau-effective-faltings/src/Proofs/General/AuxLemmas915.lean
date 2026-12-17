module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal28
public import Proofs.MvPolynomial.Mvpoly34

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294

theorem aux_lem_30109 : AuxNs4895 := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, h_step_44265, hT₁, hφ₁, hX₁⟩ := X.mvpoly_alg_hom_eq_lem hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, h_step_39170, hφ, h0, hΛ, hmo⟩ := X₁.aux_lem_22654 hF h_step_44265 hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, h_step_39170, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end AuxNs3019.AuxNs3294
