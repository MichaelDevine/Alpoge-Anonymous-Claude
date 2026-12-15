module
public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

theorem polynomial_rings_eq_lem_966 : IsPolynomialRingsEqPred854 := by
  intro h p _ k _ _ 𝒮 𝒜 P hP A _ x t f ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ hW
  obtain ⟨δ, h_step_hyp_18264, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).schemesCurvesDef_320.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have hε : y ((𝒜.loc a).schemesCurvesDef_320.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).prop_fld_1670, map_pow, hy]
    exact pow_ne_zero p hW
  obtain ⟨γ, hγ⟩ := h p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).schemesCurvesDef_320 (𝒜.loc a).schemesCurvesDef_750 _ _ _
    (h_step_hyp_18264 f) (ϖ f) y t e β (𝒜.split a) (hϖ f).1 (hϖ f).2 hε he hβ
  refine ⟨(β, γ), ?_⟩
  rwa [← hPl (β, γ) f, eval₂_map, show y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = x from
    RingHom.ext hy] at hγ

end Arithmetic2.AbelianHeights.MatrixLinearNs24
