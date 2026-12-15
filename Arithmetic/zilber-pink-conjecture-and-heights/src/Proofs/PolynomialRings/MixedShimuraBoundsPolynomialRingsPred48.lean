import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.MatrixLinear.JMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial
open PureShimuraBounds (ArtinGaloisNs818)
open MixedShimura.J (combinatoricsGraphDef_306)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsPolynomialRingsPropPred48 {g : ℕ} (r : ℕ) (B B' : CoreArithmeticNs3622 g) (B₂ : CoreArithmeticNs3622 (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : PolynomialRingsNs280}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : MatrixLinearNs1520 E₂.n, ∃ U : MatrixLinearNs1520 B₂.E.n,
  (∀ N y, E₂.ArtinGaloisNs1668 G y → E₂.SchemesCurvesNs30 G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.SchemesCurvesNs30 U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), ConvexMeasureNs1540 (B := B₂) (𝔥, U) (OptimalSubvarieties.zmodDef_96 x.1 x'.1, MatrixLinearNs806.card_abs_prod_le_lem e x.2 x'.2) ↔ CoreArithmeticNs6 B B' e₂ 𝔥 G x x'
def IsExpNcardExistsPred2 : Prop := ∀ g r (B B' : CoreArithmeticNs3622 g) (B₂ : CoreArithmeticNs3622 (g + g)) e (E₂ : PolynomialRingsNs280) e₂ R, MatrixLinearNs806.MatrixLinearStruct24 (E := B₂.D) e → MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ → g ≤ R →
  MatrixLinearNs2200 B R → MatrixLinearNs2200 B' R → MatrixLinearNs2200 B₂ R → ArtinGaloisNs818 E₂ R → IsPolynomialRingsPropPred48 r B B' B₂ e e₂ (F R)
def IsComplexAnalyticEqPred66 : Prop := ∀ F S, MvpolyPolyStruct20 F S → IsExpNcardExistsPred2 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F)
def IsMvpolyPolyLePred68 : Prop := ArtinGaloisNs2186 S 6 fun g M a _ R => ∀ (B₂ : CoreArithmeticNs3622 (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), MatrixLinearNs806.MatrixLinearStruct24 e₂ →
  MatrixLinearNs2200 B₂ R → ArtinGaloisNs298.IsAbsLePred72 s.1 → PureShimuraBounds.ConvexMeasureNs1340 a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ R (f k)) →
  (∀ p ∈ T, ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ PureShimuraBounds.ConvexMeasureNs1340 a.B.D R p.2 ∧ ConvexMeasureNs1540 (l p) (combinatoricsGraphDef_306 e₂ s p) ∧ MatrixLinearNs466 (l p) N ∧
    ∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, ArtinGaloisNs2220 x ∧ x 0 = p ∧ combinatoricsGraphDef_306 e₂ s p ∈ submoduleAbsDef (l p') (combinatoricsGraphDef_306 e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, ArtinGaloisNs1668 k (combinatoricsGraphDef_306 e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, combinatoricsGraphDef_306 e₂ s (x t) ∈ submoduleAbsDef k (combinatoricsGraphDef_306 e₂ s p)) →
      MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (k ⊓ l p') (combinatoricsGraphDef_306 e₂ s p)) fun t => diff_deriv_eq_lem (x t)
def IsPolynomialRingsEqPred1244 : Prop := CoreArithmeticNs3820 (fun F S => IsCoreArithmeticExistsPred32 F ∧ IsExpNcardExistsPred2 F ∧ IsNcardAbsExistsPred44 F S ∧ IsMvpolyPolyLePred68 F S) IsWittSubspaceExistsPred30
end MixedShimuraBounds
