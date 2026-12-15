import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs1754WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
namespace PolynomialRingsNs1754

variable (K : ArtinGaloisNs206) (supp_coeff_eq_lem_2 : IsMvpolyPolyCoeffEqZeroPred) (pf : IsMvpolyPolyEqPred120) (pl : IsMatrixEqPred6) {Γ : CoreArithmeticNs2664} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, PolynomialRingsNs1434 (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → ConvexMeasureNs106 (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : PolynomialRingsNs1072 Γ s) (hN : PolynomialRingsNs1072 Γ N) (he : PolynomialRingsNs1072 Γ e)
include K hs hN

theorem polynomial_rings_mem_lem_236 : SchemesCurvesNs588 Γ fun a => ConvexMeasureNs106 (s a) (N a) := mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K (polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1))) (artinGaloisDef_1050 K hN)

include he

theorem mvpoly_poly_eq_lem (IsConvexMeasureExistsPred82 : MatrixLinearNs466 Γ Z) (hz : IsPolynomialRingsEqPred490 Γ fun a (u : Fin (e a) × ConvexMeasureNs106 (s a) (N a)) => z a u.1 u.2)
    (hm : IsPolynomialRingsEqPred490 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    PolynomialRingsNs1076 Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K he) fun Δ σ μ t ht => matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K μ (polynomial_rings_mem_lem_236 K hs hN) :) fun Θ τ μ' q hq => ?_)
    (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K μ (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hN) (artinGaloisDef_1050 K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (witt_subspace_eq_lem_2366 K (computable_eq_lem_48 K μ μ' :) IsConvexMeasureExistsPred82 (e2 K (computable_eq_lem_48 K μ μ' :) hz (coeffDef_22 K μ' ht :) hq :) :)
  · exact (witt_subspace_eq_lem_2366 K (computable_eq_lem_48 K μ μ' :) IsConvexMeasureExistsPred82 (e2 K (computable_eq_lem_48 K μ μ' :) hm hu (coeffDef_22 K μ' ht :) :) :)

include pf pl

theorem IsCoreArithmeticEqPred2 (hF : CoreArithmeticNs1462 Γ F) (hz : IsPolynomialRingsEqPred490 Γ fun a (u : Fin (e a) × ConvexMeasureNs106 (s a) (N a)) => z a u.1 u.2)
    (hm : IsPolynomialRingsEqPred490 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    PolynomialRingsNs1076 Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (derivSumMatrixDef Y (F a)) = Y u.1 u.2 := by
  refine polynomial_rings_eq_lem_24 K (artinGaloisDef_1050 K hN) (artinGaloisDef_1050 K hN) fun Δ σ μ Y hY => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K μ (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hN) (artinGaloisDef_1050 K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (mvpoly_poly_eq_lem_1152 K μ hs :) (mvpoly_poly_eq_lem_1152 K μ hN :)).2 _ (polynomial_rings_eq_lem_3520 K μ hF :)).1 Y hY).2
  have M := computable_eq_lem_48 K μ μ'
  refine eq K (sum_eq_lem_62 K (polynomial_rings_eq_lem_6492 K M (artinGaloisDef_1050 K he) :) fun Ξ ρ μ'' t ht => ?_) (polynomial_rings_eq_lem_1446 K μ' hY hu :)
  have M' := computable_eq_lem_48 K M μ''
  have hA' := polynomial_rings_eq_lem_3520 K (computable_eq_lem_48 K μ' μ'' :) hA
  exact (core_arithmetic_le_lem_90 K (e2 K M' hm (coeffDef_22 K μ'' hu :) ht :)
    (((pf.1 Ξ _ (polynomial_rings_eq_lem_6492 K M' (polynomial_rings_mem_lem_236 K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include supp_coeff_eq_lem_2

theorem primeCardDef (hc : PolynomialRingsNs1072 Γ c) (IsConvexMeasureExistsPred82 : MatrixLinearNs466 Γ Z) (hF : CoreArithmeticNs1462 Γ F) (hz : IsPolynomialRingsEqPred490 Γ fun a (u : Fin (e a) × ConvexMeasureNs106 (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : PolynomialRingsNs280 Γ l) :
    PolynomialRingsNs1076 Γ fun a => IsSumExistsPred2 (Z a) (e a) (artinGaloisDef_1548 (c a) fun t => artinGaloisDef_450 (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : CombinatoricsGraphNs812 Γ fun a t => artinGaloisDef_450 (F a) (z a t) := core_arithmetic_ne_zero_lem_632 K (G := fun a t => artinGaloisDef_450 (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (mvpoly_poly_eq_lem_1152 K μ hs :) (mvpoly_poly_eq_lem_1152 K μ hN :)).2 _ (polynomial_rings_eq_lem_3520 K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (artinGaloisDef_1050 K hN)).1 l hl
  exact (supp_coeff_eq_lem_2.2.1 Γ _ (polynomial_rings_eq_lem_4506 K (artinGaloisDef_1050 K he) (mvpolyPolyIdealDef_200 K (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K he) hc) (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K hN) hc))) N _ hN
    ((pf.2 Γ _ (artinGaloisDef_1050 K he) N _ hN hG).2 c hc) Z e _ IsConvexMeasureExistsPred82 he (((pf.1 Γ _ (artinGaloisDef_1050 K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem IsMatrixLinearPropPred (hc : PolynomialRingsNs1072 Γ c) (IsConvexMeasureExistsPred82 : MatrixLinearNs466 Γ Z) (hF : CoreArithmeticNs1462 Γ F) : PolynomialRingsNs1076 Γ fun a => IsMatrixCoeffSumExistsPred2 (Z a) (c a) (e a) (F a) := by
  unfold IsMatrixCoeffSumExistsPred2
  refine matrix_linear_eq_lem_6810 K ((supp_coeff_eq_lem_2.1 Γ _ (polynomial_rings_mem_lem_236 K hs hN)).2 Z F e IsConvexMeasureExistsPred82 hF he).1 (wittSubspaceDef_836 K (polynomial_rings_mem_lem_236 K hs hN) (artinGaloisDef_1050 K he) fun Δ σ μ z hz =>
    wittSubspaceDef_836 K (polynomial_rings_eq_lem_6492 K μ (artinGaloisDef_1050 K he) :) (polynomial_rings_eq_lem_6492 K μ (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hN) (artinGaloisDef_1050 K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := computable_eq_lem_48 K μ μ'
  have hz' := polynomial_rings_eq_lem_934 K μ' hz
  have a1 := mvpoly_poly_eq_lem K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (mvpoly_poly_eq_lem_1152 K M hs :) (mvpoly_poly_eq_lem_1152 K M hN :) (mvpoly_poly_eq_lem_1152 K M he :) (pS K M IsConvexMeasureExistsPred82 :) hz' hm
  have a2 := IsCoreArithmeticEqPred2 K pf pl (z := fun b => z (τ b)) (mvpoly_poly_eq_lem_1152 K M hs :) (mvpoly_poly_eq_lem_1152 K M hN :) (mvpoly_poly_eq_lem_1152 K M he :) (polynomial_rings_eq_lem_3520 K M hF :) hz' hm
  refine matrix_linear_eq_lem_6810 K a1 (matrix_linear_eq_lem_6810 K a2 (polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K M (artinGaloisDef_1050 K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := computable_eq_lem_48 K M μ''
  exact (primeCardDef K supp_coeff_eq_lem_2 pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (mvpoly_poly_eq_lem_1152 K M' hs :) (mvpoly_poly_eq_lem_1152 K M' hN :) (mvpoly_poly_eq_lem_1152 K M' he :)
    (mvpoly_poly_eq_lem_1152 K M' hc :) (pS K M' IsConvexMeasureExistsPred82 :) (polynomial_rings_eq_lem_3520 K M' hF :) (polynomial_rings_eq_lem_934 K μ'' hz' :) hl :)

end PolynomialRingsNs1754

theorem polynomial_rings_eq_lem_5646 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred1704 :=
  fun f supp_coeff_eq_lem_2 pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (PolynomialRingsNs1754.IsMatrixLinearPropPred f.toArtinGaloisNs206 supp_coeff_eq_lem_2 pf pl hs hN he hk ((supp_coeff_eq_lem_2.1 Γ _ (artinGaloisDef_1050 f.toArtinGaloisNs206 hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end ProjectiveVarieties.E
