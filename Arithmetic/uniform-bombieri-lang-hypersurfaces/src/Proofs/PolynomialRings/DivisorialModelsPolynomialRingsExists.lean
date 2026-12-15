module
public import Proofs.PolynomialRings.DivisorialModelsRing
import Proofs.PolynomialRings.PolynomialRingsNs1392ArtinGalois1890
import Proofs.PolynomialRings.PolynomialRingsNs1876WittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ConvexMeasureNs2232

theorem polynomial_rings_exists_lem_800 {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, AlgOfSize g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, matrix_linear_mem_lem_1702⟩
    exact matrix_linear_mem_lem_1702 (ht.isAlgebraic.isAlgebraic _)
  have IsConvexMeasureExistsPred82 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at IsConvexMeasureExistsPred82
  push Not at IsConvexMeasureExistsPred82
  obtain ⟨H, hH, h_ne_zero_hyp_280⟩ := IsConvexMeasureExistsPred82
  obtain ⟨g, hg⟩ := PolynomialRingsNs264.PolynomialRingsNs1876.polynomial_rings_exists_of_mvpoly_poly_lem_54 H
  exact ⟨g, H, h_ne_zero_hyp_280, hg, hH⟩

end ConvexMeasureNs2232

theorem polynomial_rings_eq_lem_6174 : ConvexMeasureNs2232 := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.SchemeSetting.PolynomialRingsNs1392.polynomial_rings_prop_lem_1934 z w hz hw hgen,
    fun hz x => ConvexMeasureNs2232.polynomial_rings_exists_lem_800 z hz x⟩

end Arithmetic2.DivisorialModels
