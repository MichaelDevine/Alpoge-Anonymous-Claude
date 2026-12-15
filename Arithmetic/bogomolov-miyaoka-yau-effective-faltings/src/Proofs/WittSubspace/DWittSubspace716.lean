import Proofs.WittSubspace.DCoreArithmeticNs626

noncomputable section
namespace Arithmetic2.D
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

def wittSubspaceDef_716 : Fin 3 → Fin 5 := ![0, 1, 2]

def mvpolyPolySuppDef_10 (l : Fin 5) (j : Fin 2) : ConvexMeasureNs106 wittPrimeDef_4 := ⟨(l, (j : ℕ)), j.isLt⟩

def wittMvpolyPolyDef_58 (K : Type) [CommRing K] : CoreArithmeticNs626 K →ₐ[K] CoreArithmeticNs16 K wittPrimeDef_4 := MvPolynomial.rename fun v => mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2

def wittMvpolyPolyDef_18 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (wittSubspaceDef_716 v.1)).coeff v.2

def wittWittMvpolyDef_8 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_4) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (threeSiteGhzOrWittVar p wittPrimeDef_4 K) (rho G m0 q)

def wittMvpolyDef_14 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    CoreArithmeticNs626 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 G)).coeff i

def IsWittMvpolyPolyLtPred10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    PolynomialRingsBoxNs2 a N G →
    (mvpolyPolyMvpolyDef_416 G).IsWeightedHomogeneous (complexAnalyticDef_128 a) (a * N) ∧
    MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 G) = mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map wittPrimeDef_28)) ∧
    (∀ i < 2, wittMvpolyPolyDef_58 K (wittMvpolyDef_14 p K G i) = (wittWittMvpolyDef_8 p K G m0 0).coeff i) ∧
    (wittWittMvpolyDef_8 p K G m0 1).coeff 0 = MvPolynomial.C (wittPrimeDef_28 m0) -
      (MvPolynomial.X (mvpolyPolySuppDef_10 3 0) * MvPolynomial.X (mvpolyPolySuppDef_10 0 0) + MvPolynomial.X (mvpolyPolySuppDef_10 4 0) * MvPolynomial.X (mvpolyPolySuppDef_10 2 0)) ∧
    (∀ P : CoreArithmeticNs626 K, ev K wittPrimeDef_4 ζ (wittMvpolyPolyDef_58 K P) = MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) P) ∧
    (MvPolynomial.eval ζ (rho G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (wittMvpolyDef_14 p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : CoreArithmeticNs626 K), P.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) e →
      wittMvpolyPolyDef_58 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K (wt a) ((e : ℝ) / p) ∧ wittMvpolyPolyDef_58 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 ((e : ℝ) / p)) ∧
    IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) = wittMvpolyPolyDef_58 K (MvPolynomial.X (0, 0)) ^ p

def WittSubspaceNs190 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N IsNormExistsPred56 C0 → (mvpolyPolyMvpolyDef_416 IsNormExistsPred56).IsWeightedHomogeneous (complexAnalyticDef_128 a) (a * N) →
    CoreArithmeticNs448 p a N (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) b (mvpolyPolyMvpolyDef_374 C0)
      (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) →
    (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))).IsHomogeneous
      (a * N * (N - 1)) →
    mvpolyPolyDerivDef_46 p K (wittMvpolyDef_14 p K IsNormExistsPred56 1) = -(mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) ^ (p - 1) *
      mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) ∧
    (mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (a * (N - 1)) ∧
    (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (a * N) ∧
    (wittMvpolyDef_14 p K IsNormExistsPred56 1).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 →
      linearRecurrenceDef_156 (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) ≠ 0)

def IsMvpolyPolyWeightedHomogNeZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (polynomial_rings_lt_lem_158 abelianHeightsDef_260 Q : CoreArithmeticNs626 K) (Δ : MvPolynomial (Fin 2) K), CoreArithmeticNs2592 → IsWeightedHomogPrimeEqPred → MvpolyPolyWeightedHomogStruct → 1 ≤ a → 1 ≤ N →
    mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158 ≠ 0 → mvpolyPolyDerivDef_46 p K abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) →
    (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (a * (N - 1)) → polynomial_rings_lt_lem_158.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (a * N) →
    abelianHeightsDef_260.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * (a * N)) → Q.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (PolynomialRingsNs1498 p a N) →
    Δ.IsHomogeneous δ →
    mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (PolynomialRingsNs1498 p a N + linear_recurrence_eq_lem_486 p N), polynomial_rings_lt_lem_158, abelianHeightsDef_260} →
    ∃ P A PolynomialRingsNs1206 CoreArithmeticNs3744 : CoreArithmeticNs626 K, P.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * polynomial_rings_ne_zero_lem_12 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ polynomial_rings_lt_lem_158 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) ^ (2 * p) * MvPolynomial.eval ξ Q ^ MatrixLinearNs1090 a N) ∧
      mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * MatrixLinearNs1090 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (polynomial_rings_ne_zero_lem_12 a N + 1)) + PolynomialRingsNs1206 * polynomial_rings_lt_lem_158 ^ p + CoreArithmeticNs3744 * abelianHeightsDef_260 ∧
      A.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * (MatrixLinearNs1090 a N * δ + polynomial_rings_ne_zero_lem_12 a N) - p * (polynomial_rings_ne_zero_lem_12 a N + 1)) ∧
      PolynomialRingsNs1206.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * (MatrixLinearNs1090 a N * δ + polynomial_rings_ne_zero_lem_12 a N) - p * (a * N)) ∧
      CoreArithmeticNs3744.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p * (MatrixLinearNs1090 a N * δ + polynomial_rings_ne_zero_lem_12 a N) - p * (a * N))

def IsWittMvpolyPolyNeZeroPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_4)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A PolynomialRingsNs1206 CoreArithmeticNs3744 : CoreArithmeticNs16 K wittPrimeDef_4)
    (δ T n c k : ℕ), MvpolyPolyStruct76 → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (mvpolyPolySuppDef_10 3 0) * MvPolynomial.X (mvpolyPolySuppDef_10 0 0) + MvPolynomial.X (mvpolyPolySuppDef_10 4 0) * MvPolynomial.X (mvpolyPolySuppDef_10 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 n → A ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c → PolynomialRingsNs1206 ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c → CoreArithmeticNs3744 ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (mvpolyPolySuppDef_10 0 0), MvPolynomial.X (mvpolyPolySuppDef_10 2 0)] Δ ^ (p * T) * P =
      A * IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) ^ (n + 1) + PolynomialRingsNs1206 * (r 0).coeff 0 ^ p + CoreArithmeticNs3744 * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 k r) * IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 k

end Arithmetic2.D
