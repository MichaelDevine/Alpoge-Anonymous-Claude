import Proofs.WittSubspace.PolynomialRingsNs1542WittSubspaceEq
import Proofs.PolynomialRings.PolynomialRingsNs12ArtinGalois1126

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.PolynomialRingsNs12
open Fintype (card)

theorem polynomial_rings_eq_lem_3630 : IsWittSubspaceEqPred458 := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA val_fld_2606 hreg
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using polynomial_rings_eq_lem_5874 (w := w) (ζ k)
    · exact polynomial_rings_eq_lem_380 1
  have h_step_hyp_46074 := hreg.2.2 l
  unfold MatrixLinearNs598.artinGaloisDef_50 at h_step_hyp_46074
  have h_ne_zero_hyp_1368 : Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at h_step_hyp_46074; exact h_step_hyp_46074 rfl
  have hB0 : Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at h_step_hyp_46074; exact h_step_hyp_46074 rfl
  have h_step_hyp_8266 := artin_galois_prop_lem_1126 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (polynomial_rings_prop_of_mvpoly_poly_lem_372 c t φ hφ val_fld_2606 hA)
  have h_eq_hyp_3718 := artin_galois_prop_lem_1126 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (polynomial_rings_prop_of_mvpoly_poly_lem_372 c t φ hφ val_fld_2606 hB)
  have hsA := polynomial_rings_prop_of_mvpoly_poly_lem_1124 𝒮 c t ϑ _ φ hφ hz val_fld_2606 hA hW hreg.2.1
  have hsB := polynomial_rings_prop_of_mvpoly_poly_lem_1124 𝒮 c t ϑ _ φ hφ hz val_fld_2606 hB hW hreg.2.1
  have key := polynomial_rings_prop_lem_2034 (polynomial_rings_eq_lem_5874 (w := w) i)
    (polynomial_rings_prop_lem_558 (polynomial_rings_prop_lem_1580 hsA h_step_hyp_8266 h_ne_zero_hyp_1368) (polynomial_rings_prop_lem_1580 hsB h_eq_hyp_3718 hB0))
  refine artin_galois_prop_lem_1126 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
