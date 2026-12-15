import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362
import Proofs.CoreArithmetic.AllDegreesFormLogExpLePart2

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

section
variable {F : Type} [Field F] [NumberField F]

private theorem log_height_le_lem_50 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mvpoly_poly_le_lem_134 (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : 0 ≤ polynomialRingsDef_362 G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ hP_2 P := fun P =>
    Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _
  have h_ne_zero_hyp_1506 : 0 ≤ suppCoeffSumDef G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold polynomialRingsDef_362
  linarith [log_height_le_lem_50 α, log_height_le_lem_50 β, hP0 lam]

end

theorem abelian_heights_eq_lem_2870 : IsPolynomialRingsEqPred104 := by
  intro B hT hB a N d F _ _ _ G α β lam h_step_hyp_12456 s t hs
  have h1 := hB a N F G α β lam h_step_hyp_12456 s t hs
  have h2 := hT (B a N) F
  have h0 := mvpoly_poly_le_lem_134 G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold polynomialRingsDef_362 at h1 h3
  linarith

end Arithmetic2.AllDegreesForm
