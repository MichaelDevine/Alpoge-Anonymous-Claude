import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs1754WittSubspaceEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 PolynomialRingsNs1754

theorem PolynomialRingsNs1252.ideal_exists_of_prime_lem (K : ArtinGaloisNs206) (val_le_lem_110 : IsPolynomialRingsEqPred574) (supp_coeff_eq_lem_2 : IsMvpolyPolyCoeffEqZeroPred) (pl : IsMatrixEqPred6) {Γ : CoreArithmeticNs2664} {s N T p e : Γ.α → ℕ} {F : ∀ a, PolynomialRingsNs1434 (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : PolynomialRingsNs1072 Γ s) (hN : PolynomialRingsNs1072 Γ N) (hT : PolynomialRingsNs1072 Γ T) (hp : PolynomialRingsNs1072 Γ p) (he : PolynomialRingsNs1072 Γ e)
    (hF : CoreArithmeticNs1462 Γ F) (hy : IsPolynomialRingsEqPred490 Γ y) (hw : IsPolynomialRingsEqPred490 Γ w) : PolynomialRingsNs1076 Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, WittSubspaceNs1056 (e a) (y a) (g i j)) ∧
        ∀ α, (matrixSumMatrixDef_20 g (F a)).coeff α ∈ {t | WittSubspaceNs1056 (e a) (w a) t} := by
  have t := artinGaloisDef_1050 K hN
  refine wittSubspaceDef_836 K t t fun Δ σ μ g hg => wittSubspaceDef_836 K (polynomial_rings_eq_lem_6492 K μ t :) (polynomial_rings_eq_lem_6492 K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := computable_eq_lem_48 K μ μ'
  have a1 := polynomial_rings_eq_of_matrix_lem_20 K (polynomial_rings_eq_lem_6492 K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (polynomial_rings_eq_lem_934 K μ' hg :) hg'
  have IsConvexMeasureExistsPred82 : MatrixLinearNs466 Δ fun b => {t | WittSubspaceNs1056 (e (σ b)) (w (σ b)) t} := abs_mem_lem_412 K (Z := fun b => {t | WittSubspaceNs1056 (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((val_le_lem_110 Ξ _ (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K μ μ'' :) (artinGaloisDef_1050 K hp) :) _ _ c (mvpoly_poly_eq_lem_1152 K (computable_eq_lem_48 K μ μ'' :) he :) (polynomial_rings_eq_lem_934 K (computable_eq_lem_48 K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((supp_coeff_eq_lem_2.1 Δ _ (polynomial_rings_eq_lem_6492 K μ (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K (polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1))) t) :)).2 _ _ _ IsConvexMeasureExistsPred82
    (((pl Δ _ _ (mvpoly_poly_eq_lem_1152 K μ hs :) (mvpoly_poly_eq_lem_1152 K μ hN :)).2 _ (polynomial_rings_eq_lem_3520 K μ hF :)).1 g hg).1 (mvpoly_poly_eq_lem_1152 K μ he :)).1
  have a2 : PolynomialRingsNs1076 Δ fun b => ∀ i j, WittSubspaceNs1056 (e (σ b)) (y (σ b)) (g b i j) := by
    refine polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K μ t :) fun Ξ ρ m i hi => polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := computable_eq_lem_48 K (computable_eq_lem_48 K μ m :) m'
    exact ((val_le_lem_110 Ψ _ (polynomial_rings_eq_lem_6492 K M' (artinGaloisDef_1050 K hT) :) _ _ _ (mvpoly_poly_eq_lem_1152 K M' he :) (polynomial_rings_eq_lem_934 K M' hy :) (e2 K (computable_eq_lem_48 K m m' :) hg (coeffDef_22 K m' hi :) hj :)).2.2 :)
  exact (matrix_linear_eq_lem_6810 K a1 (polynomial_rings_eq_lem_4284 K μ' (matrix_linear_eq_lem_6810 K a2 a3) :) :)

theorem polynomial_rings_eq_lem_1294 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred998 :=
  fun f supp_coeff_eq_lem_2 _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (PolynomialRingsNs1252.ideal_exists_of_prime_lem f.toArtinGaloisNs206 f.val_fld_2642 supp_coeff_eq_lem_2 pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end ProjectiveVarieties.E
