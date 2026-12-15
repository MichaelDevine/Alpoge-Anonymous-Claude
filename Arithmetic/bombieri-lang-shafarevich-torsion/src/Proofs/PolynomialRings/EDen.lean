import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs1472MvpolyPolyEq

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 PolynomialRingsNs1472

theorem PolynomialRingsNs1920.den (K : ArtinGaloisNs206) (val : EffectiveForm.IsPolynomialRingsEqPred574) (lin_indep_exists_lem : IsPolynomialRingsExistsPred378) {Γ : CoreArithmeticNs2664} (D : Γ.α → ArtinGaloisNs2300) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : PolynomialRingsNs1072 Γ fun z => (D z).s) (hN : PolynomialRingsNs1072 Γ fun z => (D z).N)
    (hn : PolynomialRingsNs1072 Γ fun z => (D z).n) (ha : PolynomialRingsNs1072 Γ fun z => (D z).a) (hb : PolynomialRingsNs1072 Γ fun z => (D z).b) (hT : PolynomialRingsNs1072 Γ fun z => (D z).T) (hk : PolynomialRingsNs1072 Γ k) (hG : CombinatoricsGraphNs812 Γ fun z => (D z).G)
    (hy : IsPolynomialRingsEqPred490 Γ fun z => (D z).y) (hu : WittSubspaceNs282 Γ u) : PolynomialRingsNs1076 Γ fun z => u z ≠ 0 ∧ EffectiveForm.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, IsSumExistsPred76 {t | EffectiveForm.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ IsMatrixExistsPred94 {t | EffectiveForm.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := artinGaloisDef_1050 K (idealDef_4 K hs)
  have T := artinGaloisDef_1050 K hT
  have w := IsMvpolyPolyLtPred22 K Γ fun _ => Unit
  have IsConvexMeasureExistsPred82 : MatrixLinearNs466 Γ fun z => {t | EffectiveForm.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (polynomial_rings_eq_lem_6492 K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (mvpoly_poly_eq_lem_1152 K w hk) (polynomial_rings_eq_lem_934 K w hy :) (core_arithmetic_le_lem_90 K (mvpolyPolyIdealDef_116 K w hu) (submoduleDef_8 K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | EffectiveForm.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at IsConvexMeasureExistsPred82 ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := polynomial_rings_exists_lem_116 K hk (Φ := fun z e' => ∃ γ, IsSumExistsPred76 (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    lin_indep_exists_lem Δ _ (polynomial_rings_eq_lem_6492 K m J) _ (fun b => (D (σ b)).G) (mvpoly_poly_eq_lem_1152 K m hN) (polynomial_rings_le_of_mvpoly_poly_lem_2 K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m IsConvexMeasureExistsPred82 :) (mvpoly_poly_eq_lem_1152 K m hn) (mvpoly_poly_eq_lem_1152 K m ha) (mvpoly_poly_eq_lem_1152 K m hb) (mvpoly_poly_eq_lem_1152 K m hk) he
  have h3 := matrix_linear_nonempty_lem_12 K J hN (fun z => (D z).G) hG (fun z t => CombinatoricsGraphNs4 (Z z) (k z) t) fun Δ σ m t ht => prod_eq_lem_2 K (Z := fun b => Z (σ b)) (pS K m IsConvexMeasureExistsPred82 :) (mvpoly_poly_eq_lem_1152 K m hk) ht
  exact (matrix_linear_eq_lem_6810 K (polynomial_rings_ne_zero_lem_12 K hu) (matrix_linear_eq_lem_6810 K h1 (matrix_linear_eq_lem_6810 K h2 h3)) :)

theorem polynomial_rings_eq_lem_1510 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsEqPred1428 → IsPolynomialRingsExistsPred378 → IsPolynomialRingsEqPred178 IsAbelianHeightsEqPred1026 := by
  intro f mem _ polynomial_rings_eq_lem_2166 lin_indep_exists_lem Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.toArtinGaloisNs206
  have h1 := polynomial_rings_eq_lem_2166 Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (artinGaloisDef_1050 K hT)).1 (fun z => (D z).y) hy
  have h2 := polynomial_rings_eq_lem_3548 K (artinGaloisDef_1050 K (idealDef_4 K hs)) (Φ := fun z j => ArtinGaloisNs846 (artinGaloisDef_934 (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (polynomial_rings_eq_lem_6492 K m (artinGaloisDef_1050 K hN))).2 (fun b => artinGaloisDef_934 (D (τ b)).y) _ _ (pS K m en :) (mvpoly_poly_eq_lem_222 K (fun z => (D z).G) m hG hj) (mvpoly_poly_eq_lem_1152 K m hd)).2.1
  have h3 := wittSubspaceDef_1026 K (Φ := fun z u => u ≠ 0 ∧ EffectiveForm.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, IsSumExistsPred76 {t | EffectiveForm.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    IsMatrixExistsPred94 {t | EffectiveForm.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => PolynomialRingsNs1920.den K f.val_fld_2642 lin_indep_exists_lem (fun b => D (σ b)) (mvpoly_poly_eq_lem_1152 K m hs :) (mvpoly_poly_eq_lem_1152 K m hN :) (mvpoly_poly_eq_lem_1152 K m hn :) (mvpoly_poly_eq_lem_1152 K m ha :) (mvpoly_poly_eq_lem_1152 K m hb :)
      (mvpoly_poly_eq_lem_1152 K m hT :) (mvpoly_poly_eq_lem_1152 K m hk) (polynomial_rings_le_of_mvpoly_poly_lem_2 K (fun z => (D z).G) m hG) (polynomial_rings_eq_lem_934 K m hy :) hu
  exact (IsSubmoduleAbsExistsPred2 K h1 (IsSubmoduleAbsExistsPred2 K h2 h3) :)
end ProjectiveVarieties.E
