import Proofs.PolynomialRings.MixedShimuraBoundsPolynomialRingsPred48
import Proofs.PolynomialRings.NMatrixLinearNs1568
import Proofs.ComplexAnalytic.ComplexAnalyticNs128ComplexAnalyticEq
import Proofs.PolynomialRings.PolynomialRingsNs1194CoreArithmeticNs2564
import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial
open PureShimuraBounds (A ContainsSpecialLinear ArtinGaloisNs818 MatrixLinearNs1734 ConvexMeasureNs1340 PolynomialRingsNs712 ArtinGaloisStruct594 IsCombinatoricsGraphLePred60)
open PureShimuraBounds.PolynomialRingsNs120 (V MatrixLinearNs2108)
open MatrixLinearNs2372 (ArtinGaloisNs1088)
open CoreArithmeticNs1418 (CoreArithmeticNs2090 CardStruct90 polynomialRingsDef_1176)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsInjCardExistsPred : Prop := ∀ g r a M b R, CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 I)) (Y : (I → ℝ) → ArtinGaloisNs1088 (g + r)) (z : (I → ℝ) → V a) (s : polynomialRingsDef_1176 I), Fintype.card I ≤ A 9 R ∧ CardStruct90 L 20 (A 9 R) ∧
  PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128.ComplexAnalyticNs18 L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ OptimalSubvarieties.absDef_574 g r ∧ s t ≠ 0) ∧
  (∀ p, ArtinGaloisNs298.IsAbsLePred72 p → ∀ w ∈ MatrixLinearNs2108 a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, CoreArithmeticNs2090 L (A 9 R) fun t => Y t i j) ∧
  ∀ k, CoreArithmeticNs2090 L (A 9 R) fun t => s t * OptimalSubvarieties.co M (Y t) k
def coreArithmeticDef_90 {g : ℕ} (r M : ℕ) (B : CoreArithmeticNs3622 g) {κ : Type} (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) (𝔉 : IsPolynomialRingsEqPred490 B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (diff_deriv_eq_lem p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), ArtinGaloisNs2220 x ∧ MatrixLinearNs2372.ComplexAnalyticNs154 d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (diff_deriv_eq_lem (x t))) (Q l) = 0
def MvpolyPolyStruct108 : Prop := ∀ g r (B : CoreArithmeticNs3622 g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (MixedShimura.N.MatrixLinearNs1568 B r ⊕ OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (diff_deriv_eq_lem x)) (Q l) = 0) ↔ MixedShimura.N.PolynomialRingsNs756 μ d x
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsPolynomialRingsEqPred1010 : Prop := ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M → ∀ r (B : CoreArithmeticNs3622 g) R, ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R → ArtinGaloisNs818 B.D R → coreArithmeticDef_90 r M B ((S.C B.D).θ M) (ConvexMeasureNs1340 B.D R) R (F R)
def IsPolynomialRingsLePred136 : Prop := (∀ (D D' E : PolynomialRingsNs280) e R y y', MatrixLinearNs806.MatrixLinearStruct24 (E := E) e → ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → ConvexMeasureNs1340 D R y → ConvexMeasureNs1340 D' R y' → ConvexMeasureNs1340 E (F R) (MatrixLinearNs806.card_abs_prod_le_lem e y y')) ∧
  ∀ g (D : PolynomialRingsNs280) ρ π R (τ : ArtinGaloisNs1088 g), MatrixLinearNs806.IsInjSumIffPred D ρ π → g ≤ R → ArtinGaloisNs818 D R → (∀ i, MatrixLinearNs1734 R (ρ (Pi.single i 1))) → MatrixLinearNs2372.CombinatoricsGraphNs10 (1 / R) τ →
    ConvexMeasureNs1340 D (F R) (π τ)
def IsPolynomialRingsExistsPred352 : Prop := ∀ g r (B : CoreArithmeticNs3622 g) R, g + r ≤ R → MatrixLinearNs2200 B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → OptimalSubvarieties.IsSubmoduleMatrixAbsLePred (1 / R) p.1 → ConvexMeasureNs1340 B.D R p.2 →
  ConvexMeasureNs1540 l p → MatrixLinearNs466 l N → ∃ v, MixedShimura.N.ArtinGaloisNs2300 l (F R * N ^ F R) v
def IsPolynomialRingsEqPred1446 : Prop := OptimalSubvarieties.IsSubmoduleAbsIffPred2 → PureShimura.F.MatrixLinearNs992 → PolynomialRingsNs712 F → PureShimuraBounds.IsArtinGaloisExistsPred504 F → IsPolynomialRingsLePred136 F → IsPolynomialRingsExistsPred352 (IsCombinatoricsGraphLePred60 F)
def IsPolynomialRingsEqPred1316 : Prop := IsInjCardExistsPred → ArtinGaloisStruct594 F → PureShimuraBounds.PolynomialRingsNs120.IsMvpolyPolyIdealExistsPred54 F → PureShimuraBounds.PolynomialRingsNs1194.IsCoprimeMemPred4 F S → IsPolynomialRingsEqPred1010 (IsCombinatoricsGraphLePred60 F) S
def IsMatrixLinearEqPred1772 : Prop := MvpolyPolyStruct108 → PolynomialRingsNs712 F → IsPolynomialRingsEqPred1010 F S → IsPolynomialRingsLePred136 F → IsPolynomialRingsExistsPred352 F → IsNcardAbsExistsPred44 (IsCombinatoricsGraphLePred60 F) S ∧ IsMvpolyPolyLePred68 (IsCombinatoricsGraphLePred60 F) S
end MixedShimuraBounds.C
