module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.WittSubspace.PolynomialRingsNs1982IdealIffFin
public import Proofs.AbelianHeights.LogCotangentCoeffHeight

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1916
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem fin_place_ideal_norm_ideal_le_lem (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_coeff_ne_hyp : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z ∧
      ∀ u ∉ V, IsFinPlacePropPred2 ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := PolynomialRingsNs1982.coprime_exists_of_sum_lem ω z ho h_coeff_ne_hyp 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem abelian_heights_le_of_mvpoly_poly_lem_22 (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem discr_log_abs_le_lem_16 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end Corollaries.LogCotangent.MatrixLinearNs1916
