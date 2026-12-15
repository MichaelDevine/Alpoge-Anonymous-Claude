import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs8
import Proofs.CoreArithmetic.IntegralPointsNatDegLt
import Proofs.WittSubspace.DWittSubspace716

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open D (CoreArithmeticNs626 wittMvpolyPolyDef_84 mvpolyPolyDef_518 mvpolyPolyDerivDef_46 ConvexMeasureNs1494 CoreArithmeticNs42 linearRecurrenceDef_156 wittPrimeDef_4 wittPrimeDef_28 mvpolyPolySuppDef_10 wittMvpolyPolyDef_58 wittMvpolyPolyDef_18)

def wittSubspaceDef_888 (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def core_arithmetic_eq_of_matrix_lem_476 (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : CoreArithmeticNs626 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : CoreArithmeticNs626 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def mvpolyPolyMvpolyDef_344 (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : CoreArithmeticNs626 K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : CoreArithmeticNs626 K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def ComplexAnalyticNs62 (p a N : ℕ) (q qs core_arithmetic_eq_lem_856 : K[X][X]) : CoreArithmeticNs626 K :=
  hom a N (2 * N * PolynomialRingsNs1498 p a N) q + hom a N (2 * N * PolynomialRingsNs1498 p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * PolynomialRingsNs1498 p a N - p * (2 * N + 1)) core_arithmetic_eq_lem_856 * lead p (2 * N) 0
def CoreArithmeticNs1616 (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : CoreArithmeticNs626 K :=
  ∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j (mvpolyPolyDef_1266 a N G) ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0
structure WittMvpolyStruct2 (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (wittSubspaceDef_888 a N) (p * (2 * N * (a * N)))
  discrDef_14 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (mvpolyPolyDef_1266 a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    mvpolyPolyDef_1266 a N G ^ (p - 1) * MvPolynomial.pderiv j (mvpolyPolyDef_1266 a N G)
end

def wittMvpolyPolyDef_78 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : CoreArithmeticNs626 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyDef_1266 a N G)).coeff i
def wittWittMvpolyDef_8 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_4) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (threeSiteGhzOrWittVar p wittPrimeDef_4 K) (rho a N G m0 q)

def CombinatoricsGraphNs26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  WittSubspaceNs8 a N G → ∃ C0, WittMvpolyStruct2 p a N (G.map (mapRingHom wittPrimeDef_28)) C0 ∧
    wittMvpolyPolyDef_78 p K a N G 0 = mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N (G.map (mapRingHom wittPrimeDef_28))) ∧ wittMvpolyPolyDef_78 p K a N G 1 = CoreArithmeticNs1616 p a N (G.map (mapRingHom wittPrimeDef_28)) C0

def WittSubspaceNs570 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), Data2 a N l G → Irreducible G → WittMvpolyStruct2 p a N G C0 →
  ∃ b, CoreArithmeticNs448 p a N G b (mvpolyPolyMvpolyDef_344 C0) (norm_integral_eq_of_measurable_lem G (derivative G))

def WittSubspaceNs190 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), CoreArithmeticNs448 p a N G b (mvpolyPolyMvpolyDef_344 C0) Δ → WittMvpolyStruct2 p a N G C0 →
  mvpolyPolyDerivDef_46 p K (CoreArithmeticNs1616 p a N G C0) = -(mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G) ^ (p - 1) * mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G))) ∧
  (mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G))).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (2 * N * (a * (N - 1))) ∧
  (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G)).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (2 * N * (a * N)) ∧
  (CoreArithmeticNs1616 p a N G C0).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    linearRecurrenceDef_156 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (mvpolyPolyDerivDef_46 p K (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G))) ≠ 0

def WittSubspaceNs1008 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), CoreArithmeticNs448 p a N G b (mvpolyPolyMvpolyDef_344 C0) Δ → WittMvpolyStruct2 p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs core_arithmetic_eq_lem_856 ρ R R' : K[X][X], CoreArithmeticNs3798 p a N Δ (linear_recurrence_eq_lem_486 p N : ℤ) R R' → ConvexMeasureNs1494 a (D.PolynomialRingsNs1498 p a N : ℕ) q →
    ConvexMeasureNs1494 a ((D.PolynomialRingsNs1498 p a N : ℤ) - (a + 1) * p) qs → ConvexMeasureNs1494 a ((D.PolynomialRingsNs1498 p a N : ℤ) - 2 * p) core_arithmetic_eq_lem_856 →
    ConvexMeasureNs1494 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + mvpolyPolyMvpolyDef_344 C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * core_arithmetic_eq_lem_856 - (R' + D.matrix_det_sum_eq_lem G ^ p * ρ) →
    (ComplexAnalyticNs62 p a N q qs core_arithmetic_eq_lem_856).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (2 * N * PolynomialRingsNs1498 p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * ComplexAnalyticNs62 p a N q qs core_arithmetic_eq_lem_856 ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * PolynomialRingsNs1498 p a N + 2 * N * linear_recurrence_eq_lem_486 p N), mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G), CoreArithmeticNs1616 p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G)) = 0 → MvPolynomial.eval ξ (CoreArithmeticNs1616 p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      linearRecurrenceDef_156 R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        linearRecurrenceDef_156 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (ComplexAnalyticNs62 p a N q qs core_arithmetic_eq_lem_856) ≠ 0

def WittSubspaceNs960 : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : CoreArithmeticNs626 K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (2 * N * (T * δ))

def WittSubspaceNs440 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (polynomial_rings_lt_lem_158 abelianHeightsDef_260 Q abelianHeightsDef_396 : CoreArithmeticNs626 K), ω 2 = 1 → mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158 ≠ 0 → mvpolyPolyDerivDef_46 p K abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) →
  (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) eg → polynomial_rings_lt_lem_158.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (eg + ω 1) →
  abelianHeightsDef_260.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) D →
  abelianHeightsDef_396.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) δ → abelianHeightsDef_396 ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), polynomial_rings_lt_lem_158, abelianHeightsDef_260} →
  e ≤ T * (D + κ) →
  ∃ P A PolynomialRingsNs1206 CoreArithmeticNs3744 : CoreArithmeticNs626 K, P.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ polynomial_rings_lt_lem_158 = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (mvpolyPolyDerivDef_46 p K polynomial_rings_lt_lem_158) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    abelianHeightsDef_396 ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + PolynomialRingsNs1206 * polynomial_rings_lt_lem_158 ^ p + CoreArithmeticNs3744 * abelianHeightsDef_260 ∧
    A.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    PolynomialRingsNs1206.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    CoreArithmeticNs3744.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def WittSubspaceNs12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_4)) (m : K) (P A PolynomialRingsNs1206 CoreArithmeticNs3744 : CoreArithmeticNs16 K wittPrimeDef_4) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (mvpolyPolySuppDef_10 3 0) * MvPolynomial.X (mvpolyPolySuppDef_10 0 0) + MvPolynomial.X (mvpolyPolySuppDef_10 4 0) * MvPolynomial.X (mvpolyPolySuppDef_10 2 0)) →
  P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c → A ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c → PolynomialRingsNs1206 ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c → CoreArithmeticNs3744 ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 c →
  MvPolynomial.X (mvpolyPolySuppDef_10 2 0) ^ (p * e) * P =
    A * IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) ^ (n + 1) + PolynomialRingsNs1206 * (r 0).coeff 0 ^ p + CoreArithmeticNs3744 * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 k r) * IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 k

def WittSubspaceNs378 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, wittMvpolyPolyDef_58 K (wittMvpolyPolyDef_78 p K a N G i) = (wittWittMvpolyDef_8 p K a N G m0 0).coeff i) ∧
  (wittWittMvpolyDef_8 p K a N G m0 1).coeff 0 = MvPolynomial.C (wittPrimeDef_28 m0) -
    (MvPolynomial.X (mvpolyPolySuppDef_10 3 0) * MvPolynomial.X (mvpolyPolySuppDef_10 0 0) + MvPolynomial.X (mvpolyPolySuppDef_10 4 0) * MvPolynomial.X (mvpolyPolySuppDef_10 2 0)) ∧
  (∀ P : CoreArithmeticNs626 K, ev K wittPrimeDef_4 ζ (wittMvpolyPolyDef_58 K P) = MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) P) ∧
  (MvPolynomial.eval ζ (rho a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (wittMvpolyPolyDef_78 p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : CoreArithmeticNs626 K), P.IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) e →
    wittMvpolyPolyDef_58 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ wittMvpolyPolyDef_58 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 ((e : ℝ) / p)) ∧
  IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) = wittMvpolyPolyDef_58 K (MvPolynomial.X (0, 0)) ^ p

def WittSubspaceNs1010 : Prop := PrimeStruct8 → PrimeStruct50 → CombinatoricsGraphNs26 → WittSubspaceNs570 → WittSubspaceNs190 → WittSubspaceNs1008 → WittSubspaceNs960 → WittSubspaceNs440 → WittSubspaceNs12 →
  WittSubspaceNs378 → IsWittMvpolyPolyLtPred18

end Arithmetic2.IntegralPoints
