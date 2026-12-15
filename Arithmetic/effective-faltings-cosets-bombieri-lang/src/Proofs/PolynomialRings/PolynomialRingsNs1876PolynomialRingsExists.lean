module
public import Proofs.PolynomialRings.PolynomialRingsNs1876WittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem polynomial_rings_exists_lem_800 (P : Pair) {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (b : Fin (P.M + 1)) :
    ∃ g, AlgOfSize g (P.x ∘ T) (P.x b) := by
  classical
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, ht⟩
    have := hT.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic (P.x b))
  have IsConvexMeasureExistsPred82 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at IsConvexMeasureExistsPred82
  push Not at IsConvexMeasureExistsPred82
  obtain ⟨H, hH, coeff_ne_zero_of_val_lem⟩ := IsConvexMeasureExistsPred82
  obtain ⟨g, hg⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_54 H
  exact ⟨g, H, coeff_ne_zero_of_val_lem, hg, hH⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
