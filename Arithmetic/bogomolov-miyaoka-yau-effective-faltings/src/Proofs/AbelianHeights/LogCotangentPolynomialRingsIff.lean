module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem PolynomialRingsNs1216.polynomial_rings_iff_of_mvpoly_poly_lem_76 (ω : PolynomialRingsNs1216 ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.WittSubspaceNs904 (c • z) ↔ ω.WittSubspaceNs904 z := by
  have coeff_ne_zero_of_val_lem : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_eq_hyp_4880 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold PolynomialRingsNs1216.WittSubspaceNs904
  simp_rw [coeff_ne_zero_of_val_lem, h_eq_hyp_4880]

theorem PolynomialRingsNs1216.artin_galois_eq_lem_3098 (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (c • z) = ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have core_arithmetic_eq_lem_15176 : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left core_arithmetic_eq_lem_15176
  unfold PolynomialRingsNs1216.IsPrimeSpectrumIdealNormIdealExistsPred14
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end Corollaries.LogCotangent
