import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1664ConvexMeasureNs1494Part2
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPolyDerivPart3
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPoly892Part2
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPolyEqPart6
import Proofs.PolynomialRings.PolynomialRingsNs1664CoeffEqNatPart2
import Proofs.PolynomialRings.PolynomialRingsNs1664PolynomialRingsEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1664DerivNeZeroPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs1664MvpolyPolyEqPart2

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

theorem mvpoly_poly_deriv_lt_lem_2 [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : Smooth2 N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : ArtinGaloisNs1316 F, h ∣ tensor_liouville_le_lem_2 (IsSumEqZeroPred6 G u v) (derivative (IsSumEqZeroPred6 G u v)) →
      h ∣ tensor_liouville_le_lem_2 (IsSumEqZeroPred6 G u v) (mvpolyPolyDerivDef_68 (IsSumEqZeroPred6 G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := IsSumEqZeroPred6 G u v
  have hF : PolynomialRingsNs232 1 N G' := polynomial_rings_prop_of_mvpoly_poly_lem_720 hS.1 hc
  have hΔ : tensor_liouville_le_lem_2 G' (derivative G') ≠ 0 := deriv_ne_zero_lem_10 hF.monic (irred_prop_of_mvpoly_poly_lem_14 hS hc)
  obtain ⟨j, hj, h_step_hyp_16642⟩ := integral_le_of_convex_lem hF hΔ (fun x y z hp => deriv_ne_zero_of_mvpoly_poly_lem_8 hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have IsPolyCoeffNatDegLePred6 : (tensor_liouville_le_lem_2 G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      Curves.deriv_prop_lem_34 hF
  have h0 : h.totalDegree = 0 := by
    refine tot_deg_eq_zero_of_mvpoly_poly_lem_6 IsPolyCoeffNatDegLePred6 hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [mvpoly_poly_eq_lem_1598 _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (mvpoly_poly_iff_lem_54 (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact h_step_hyp_16642 x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
