import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsDomainNs2DomainSuppCoeffSum
import Proofs.PolynomialRings.PolynomialRingsNs1176CoeffEqZero
import Proofs.PolynomialRings.PolynomialRingsDomainNsDomainMatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs470SubmoduleMem90

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

open ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma submodule_eq_lem_144 (hB : PolynomialRingsNs634) (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 D} {X : Fin 3 → D⸨X⸩}
    (hP : IsCoeffExistsPred28 δ G X) {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (IsPolynomialRingsLePred156 δ E)) = ⊤ := by
  let := hD.toField
  exact ConvexMeasureNs1032.MatrixLinearNs8.MatrixLinearNs470.submodule_eq_of_coeff_lem hB hK hP hE fun c =>
    (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs.coeff_eq_lem_152 hB hK hP hE c).mp

end Domain

theorem matrix_linear_eq_lem_12348 : IsCoreArithmeticEqPred1900 := by
  intro hB hK δ R _ G X hP
  refine ⟨IsPolynomialRingsLePred156 δ (fun n => IsPolynomialRingsLtPred6 hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := polynomial_rings_eq_lem_5742 hB hP φ
  have hE := polynomial_rings_eq_lem_2790 hB hP φ
  simp only [← polynomial_rings_eq_lem_4866 hP φ]
  exact ⟨ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs.coeff_eq_lem_152 hB hK hP' hE,
    ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1176.coeff_eq_zero_lem_206 hB hK hP' hE, submodule_eq_lem_144 hB hK hP' hE⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs482
