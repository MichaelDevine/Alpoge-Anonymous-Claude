import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs1472MvpolyPolyEq

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 PolynomialRingsNs1472

theorem PolynomialRingsNs1472.artin_galois_exists_lem_670 (K : ArtinGaloisNs206) (mem : IsMvpolyPolyCoeffEqZeroPred) (matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyEqPred120) (idealMatrixDetDef : IsMatrixEqPred6) (can : IsPolynomialRingsEqPred442) (has_deriv_deriv_eq_lem_10 : IsPolynomialRingsEqPred96) {Γ : CoreArithmeticNs2664} (D : Γ.α → ArtinGaloisNs2300) {e : Γ.α → ℕ} (hs : PolynomialRingsNs1072 Γ fun z => (D z).s)
    (hN : PolynomialRingsNs1072 Γ fun z => (D z).N) (hn : PolynomialRingsNs1072 Γ fun z => (D z).n) (hd : PolynomialRingsNs1072 Γ fun z => (D z).d) (ha : PolynomialRingsNs1072 Γ fun z => (D z).a) (hb : PolynomialRingsNs1072 Γ fun z => (D z).b) (he : PolynomialRingsNs1072 Γ e)
    (hG : CombinatoricsGraphNs812 Γ fun z => (D z).G) : PolynomialRingsNs1076 Γ fun z => ConvexMeasureNs14 (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := artinGaloisDef_1050 K (idealDef_4 K hs)
  have V := artinGaloisDef_1050 K hN
  have c := polynomial_rings_eq_lem_4442 K hN (idealDef_4 K hn)
  have s := has_deriv_deriv_eq_lem_10 Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := matrix_linear_eq_lem_6810 K (norm_le_lem_1184 K (IsAbelianHeightsLePred24 1) hd) (norm_le_lem_1184 K (idealDef_4 K hn) hN)
  have h2 := polynomial_rings_eq_lem_3548 K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (polynomial_rings_eq_lem_6492 K m V)).2 (fun _ => Set.univ) _ _ (abs_mem_lem_224 K Θ) (mvpoly_poly_eq_lem_222 K (fun z => (D z).G) m hG hj) (mvpoly_poly_eq_lem_1152 K m hd)).2.2.1
  have h3 := ((idealMatrixDetDef Γ _ _ hs hN).2 _ ((idealMatrixDetDef Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (matrix_linear_eq_of_mvpoly_poly_lem_274.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := polynomial_rings_eq_lem_3548 K V (Φ := fun z l => IsSumExistsPred2 Set.univ (e z) (artinGaloisDef_1548 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (matrix_linear_eq_of_mvpoly_poly_lem_274.1 Θ _ (polynomial_rings_eq_lem_6492 K m V)).1 l hl
    exact mem.2.1 Θ _ (polynomial_rings_eq_lem_6492 K m (polynomial_rings_eq_lem_4506 K J (mvpolyPolyIdealDef_200 K (polynomial_rings_eq_lem_2716 K J c) (polynomial_rings_eq_lem_2716 K V c)))) _ (fun b => artinGaloisDef_1548 ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (mvpoly_poly_eq_lem_1152 K m hN)
      (polynomial_rings_le_of_mvpoly_poly_lem_2 K (fun z => artinGaloisDef_1548 ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (abs_mem_lem_224 K Θ) (mvpoly_poly_eq_lem_1152 K m he) (((matrix_linear_eq_of_mvpoly_poly_lem_274.1 Θ _ (polynomial_rings_eq_lem_6492 K m V)).2.2.1 _ _ x x).2.2.2.1 _ (mvpoly_poly_eq_lem_1152 K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (matrix_linear_eq_lem_6810 K h1 (matrix_linear_eq_lem_6810 K h2 (matrix_linear_eq_lem_6810 K h3 (matrix_linear_eq_lem_6810 K s.1 (matrix_linear_eq_lem_6810 K s.2 (IsSubmoduleAbsExistsPred2 K h4 h5))))) :)

theorem polynomial_rings_eq_lem_5714 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 → IsPolynomialRingsEqPred442 → IsPolynomialRingsEqPred96 → IsPolynomialRingsEqPred1428 := by
  intro f mem matrix_linear_eq_of_mvpoly_poly_lem_274 idealMatrixDetDef can has_deriv_deriv_eq_lem_10 Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.toArtinGaloisNs206
  exact polynomial_rings_le_lem_1320 K hk (Φ := fun z e => ConvexMeasureNs14 (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => PolynomialRingsNs1472.artin_galois_exists_lem_670 K mem matrix_linear_eq_of_mvpoly_poly_lem_274 idealMatrixDetDef can has_deriv_deriv_eq_lem_10 (fun b => D (σ b)) (mvpoly_poly_eq_lem_1152 K m hs :) (mvpoly_poly_eq_lem_1152 K m hN :)
    (mvpoly_poly_eq_lem_1152 K m hn :) (mvpoly_poly_eq_lem_1152 K m hd :) (mvpoly_poly_eq_lem_1152 K m ha :) (mvpoly_poly_eq_lem_1152 K m hb :) he (polynomial_rings_le_of_mvpoly_poly_lem_2 K (fun z => (D z).G) m hG)
end ProjectiveVarieties.E
