import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs1754WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 PolynomialRingsNs1754

theorem polynomial_rings_eq_lem_2582 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred178 IsDetCoeffNeZeroPred := by
  intro f supp_coeff_eq_lem_2 _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.toArtinGaloisNs206
  have t := artinGaloisDef_1050 K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have IsConvexMeasureExistsPred82 := (supp_coeff_eq_lem_2.1 Γ _ (artinGaloisDef_1050 K hT)).1 _ hy
  have c := (supp_coeff_eq_lem_2.1 Γ _ (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K (polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1))) t)).2
  have a1 := polynomial_rings_ne_zero_lem_12 K (f.more.2.2.2 Γ _ _ hN hg)
  have polynomial_rings_le_lem_1056 : PolynomialRingsNs1076 Γ fun z => ∀ i j, WittSubspaceNs1056 (k z) (D z).y ((D z).g i j) := by
    refine polynomial_rings_eq_lem_3548 K t fun Δ σ m i hi => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m t :) fun Θ τ m' j hj => ?_
    have M := computable_eq_lem_48 K m m'
    exact ((f.val_fld_2642 Θ _ (polynomial_rings_eq_lem_6492 K M (artinGaloisDef_1050 K hT) :) _ _ _ (mvpoly_poly_eq_lem_1152 K M hk :) (polynomial_rings_eq_lem_934 K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (coeffDef_22 K m' hi :) hj :)).2.2 :)
  exact (IsSubmoduleAbsExistsPred2 K a1 (IsSubmoduleAbsExistsPred2 K p.2.2 (IsSubmoduleAbsExistsPred2 K (c _ _ _ IsConvexMeasureExistsPred82 hF hk).1 (IsSubmoduleAbsExistsPred2 K (c _ _ _ IsConvexMeasureExistsPred82 (p.1 (fun z => (D z).g) hg).1 hk).1 polynomial_rings_le_lem_1056))) :)

end ProjectiveVarieties.E
