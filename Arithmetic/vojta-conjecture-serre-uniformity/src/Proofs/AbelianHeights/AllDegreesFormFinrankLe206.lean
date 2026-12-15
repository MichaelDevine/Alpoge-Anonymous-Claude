import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial Arithmetic2.D

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_206 : 1 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := log_le_lem_1510 F
  unfold finrankLogDef_14
  nlinarith

theorem mvpoly_poly_le_lem_134 (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : 0 ≤ polynomialRingsDef_362 G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ AbcStatement.ht x := fun x => by
    unfold AbcStatement.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : ArtinGaloisNs1316 F, 0 ≤ hP_2 P := fun P => by
    unfold hP_2
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ suppCoeffSumDef G := by
    unfold suppCoeffSumDef
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold polynomialRingsDef_362
  linarith [h₀ α, h₀ β, h₁ lam]

end Arithmetic2.AllDegreesForm
