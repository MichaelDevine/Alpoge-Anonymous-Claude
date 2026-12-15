import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.PolynomialRingsNs1194CoreArithmeticNs2564
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.H
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 IsArtinGaloisEqPred1512 ArtinGaloisNs818 MatrixLinearNs1734 ExplicitInequalities)
open MatrixLinearNs2372 (ConvexMeasureNs1122 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 absDef_314)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
def IsMatrixExistsPred92 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ConvexMeasureNs1540 U y → ∃ (H : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.deriv_sum_eq_of_coeff_lem U ∧ y - submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ ∈ matrixLinearDef_666 (U ⊓ D.cen U) ∧
  (fun x => submoduleMatrixMatrixDef_2 φ *ᵥ x + (y - submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀)) '' H.X = D.submoduleAbsDef U y
def IsProdExistsPred10 : Prop := MatrixLinearNs806.IsMatrixLinearEqPred320 fun g D _ π => ∀ M 𝒯 R, MatrixLinearNs2372.ConvexMeasureCellNs8 g M 𝒯 → 3 ∣ M → ContainsSpecialLinear R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → MatrixLinearNs2372.ArtinGaloisNs1088 g), CoreArithmeticNs3740.ConvexMeasureCellNs8 D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ absDef_314 g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ MatrixLinearNs806.MvpolyPolyDerivStruct34 D M Λ k fun y (I : Fin m → MatrixLinearNs2372.MatrixLinearNs1568 g M) => H y * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t y) (I l)
def IsMatrixLinearEqPred1446 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯 → ContainsSpecialLinear R → Fintype.card κ ≤ R → MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Y →
  Maximal (fun W => MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ Y) Z → (IsArtinGaloisEqPred1512 R fun z => ∃ p ∈ Y, ConvexMeasureNs1122 (θ p) z) → IsArtinGaloisEqPred1512 (A 9 R) fun z => ∃ p ∈ Z, ConvexMeasureNs1122 (θ p) z
def IsNcardExistsPred28 : Prop := ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → ∀ r R, ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R → ∀ (𝔥 : MatrixLinearNs2372.Lie (g + r)) T, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T → OptimalSubvarieties.MatrixLinearNs466 𝔥 R →
  IsArtinGaloisEqPred1512 (A 30 R) fun z => ∃ T' ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T), ConvexMeasureNs1122 (OptimalSubvarieties.co M T') z
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsValExistsPred90 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∀ U y, D.ConvexMeasureNs1540 U y → (∃ n ≤ R, D.SchemesCurvesNs30 U n) →
  IsArtinGaloisEqPred1512 (F R) fun z => ∃ x ∈ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y), ConvexMeasureNs1122 ((S.C D).θ 3 x) z
def IsCoreArithmeticEqPred2258 : Prop := IsMatrixExistsPred92 → ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → PureShimuraBounds.IsArtinGaloisExistsPred504 F → PureShimuraBounds.MatrixLinearNs1292.IsMatrixExistsPred66 F → PureShimuraBounds.PolynomialRingsNs736.IsCardExistsPred114 F → IsValExistsPred90 (IsCombinatoricsGraphLePred60 F) S
def IsMatrixLinearExistsPred208 : Prop := MatrixLinearNs806.IsMatrixLinearEqPred320 fun g D ρ π => ∀ M R, ArtinGaloisNs298.ConvexMeasureSitesNs 8 g M → CoreArithmeticNs1418.E 95 M ≤ R → g ≤ R → ArtinGaloisNs818 D R → (∀ i, MatrixLinearNs1734 R (ρ (Pi.single i 1))) →
  ∃ G, IsArtinGaloisEqPred1512 (F R) G ∧ ∀ τ ∈ absDef_314 g, ∀ y ∈ D.X, ∀ a b, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) a → ConvexMeasureNs1122 ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {π τ})
def IsMatrixLinearEqPred1640 : Prop := IsProdExistsPred10 → PureShimuraBounds.PolynomialRingsNs1402.IsCompactMatrixNormExistsPred2 → PureShimuraBounds.PolynomialRingsNs1402.IsMatrixCardExistsPred4 → PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticLePred84 → PureShimuraBounds.MatrixLinearNs1876.IsArtinGaloisLtPred24 → PureShimuraBounds.MatrixLinearNs1876.IsFinrankExistsPred96 → PureShimuraBounds.MatrixLinearNs1876.IsFinrankLePred64 →
  ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → PureShimuraBounds.PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F → PureShimuraBounds.PolynomialRingsNs1194.IsFinrankLogAbsExistsPred F S → IsMatrixLinearExistsPred208 (IsCombinatoricsGraphLePred60 F) S
def IsAbsExistsPred372 : Prop := ArtinGaloisStruct382 fun g r B => ∀ R (l : B.L r) x, MatrixLinearNs2200 B R → g + r ≤ R → ConvexMeasureNs1540 l x → MatrixLinearNs466 l R → ∃ U, ConvexMeasureNs1540 (l.1, U) x ∧ submoduleAbsDef (l.1, U) x = submoduleAbsDef l x ∧
  (∃ n ≤ F R, B.E.SchemesCurvesNs30 U n) ∧ ∀ γ, OptimalSubvarieties.MatrixLinearNs1276 γ → ∀ η ∈ B.E.core_arithmetic_eq_of_matrix_lem_476 3, ∀ z ∈ B.X r, z.1 ∈ MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef l.1 x.1 →
    B.IsMatrixLinearLePred z ∈ arithmeticAction η '' B.E.submoduleAbsDef U (B.IsMatrixLinearLePred x) → ∃ k, ArtinGaloisNs1668 k z ∧ finrankDef_12 k z ≤ finrankDef_12 l x ∧
      submoduleAbsDef k z = {w ∈ B.X r | w.1 ∈ MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ B.IsMatrixLinearLePred w ∈ arithmeticAction η '' B.E.submoduleAbsDef U (B.IsMatrixLinearLePred x)}
def IsCoreArithmeticEqPred1558 : Prop := ∀ F, PolynomialRingsNs712 F → PureShimuraBounds.IsArtinGaloisExistsPred504 F → IsAbsExistsPred372 (IsCombinatoricsGraphLePred60 F)
def IsCoreArithmeticEqPred2408 : Prop := IsMatrixLinearEqPred1446 → IsNcardExistsPred28 → IsPolynomialRingsEqPred1482 → WittSubspaceNs918.IsAbsMemPred24 8 → WittSubspaceNs918.IsWittSubspaceIffPred12 8 → ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → IsValExistsPred90 F S → IsMatrixLinearExistsPred208 F S → IsAbsExistsPred372 F → IsPolynomialRingsExistsPred490 (IsCombinatoricsGraphLePred60 F) S
end MixedShimuraBounds.H
