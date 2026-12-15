module

public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

private theorem core_arithmetic_prop_of_prime_lem_84 (hS : IsPrimeExistsPred228) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : MatrixLinearNs708 k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : ArtinGaloisNs80 𝒮 R) : ∃ δ : M.val_fld_1912 → R, CoreArithmeticNs1076 p M.schemesCurvesDef_320.base 1 δ := by
  have := M.smooth
  have h : M.schemesCurvesDef_320.base.comp (algebraMap ℤ M.val_fld_1912) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.val_fld_1912 R M.schemesCurvesDef_320.base 1 _ (h ▸ core_arithmetic_eq_of_prime_lem_104)
  exact ⟨δ, hδ⟩

theorem core_arithmetic_eq_lem_23298 : IsPolynomialRingsEqPred152 := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.schemesCurvesDef_320.injective p
  obtain ⟨δ, hδ⟩ := core_arithmetic_prop_of_prime_lem_84 hS p M
  have matrix_eq_zero_lem_168 f := hF p M.val_fld_1912 R 𝒮.Coord _ _ (M.schemesCurvesDef_726 f) M.schemesCurvesDef_320.base δ hδ
  choose h_step_hyp_18264 h_irred_hyp_4 using fun f => hE p _ _ _ _ _ _ _ _ M.schemesCurvesDef_320 _ _ (matrix_eq_zero_lem_168 f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.schemesCurvesDef_320 _ _ ((matrix_eq_zero_lem_168 f).2.1 i)
  exact ⟨fun l f => M.schemesCurvesDef_750.polynomial l.1 l.2 (h_step_hyp_18264 f) (ϖ f), δ, h_step_hyp_18264, ϖ, hδ,
    fun f => ⟨h_irred_hyp_4 f, hϖ f⟩, fun _ _ => rfl⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
