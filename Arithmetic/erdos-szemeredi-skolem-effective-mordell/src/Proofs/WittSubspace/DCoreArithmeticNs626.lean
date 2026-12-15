import Proofs.LinearRecurrence.DLinearRecurrence156

noncomputable section
namespace Arithmetic2.D
open Polynomial

abbrev CoreArithmeticNs626 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def wittMvpolyPolyDef_84 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (CoreArithmeticNs626 K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def mvpolyPolyDef_518 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] CoreArithmeticNs626 K := MvPolynomial.rename fun j => (j, 0)
def complexAnalyticDef_128 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def mvpolyPolyDef_388 (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * complexAnalyticDef_128 a v.1
def mvpolyPolyMvpolyDef_416 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def mvpolyPolyDef_1364 (Δ : ArtinGaloisNs1316 K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def mvpolyPolyCoeffDef_20 (G : (ArtinGaloisNs1316 K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def mvpolyPolyMvpolyDef_374 (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def mvpolyPolyDef_988 (a e : ℕ) (u : K[X][X]) : CoreArithmeticNs626 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : CoreArithmeticNs626 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def PolynomialRingsNs120 (p : ℕ) : CoreArithmeticNs626 K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def mvpolyPolyDef_1242 (p a : ℕ) : CoreArithmeticNs626 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : CoreArithmeticNs626 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def ComplexAnalyticNs62 (p a N : ℕ) (q qs core_arithmetic_eq_lem_856 : K[X][X]) : CoreArithmeticNs626 K :=
  mvpolyPolyDef_988 a (PolynomialRingsNs1498 p a N) q + mvpolyPolyDef_988 a (PolynomialRingsNs1498 p a N - (a + 1) * p) qs * mvpolyPolyDef_1242 p a + mvpolyPolyDef_988 a (PolynomialRingsNs1498 p a N - 2 * p) core_arithmetic_eq_lem_856 * PolynomialRingsNs120 p
end

def idealSumDef {B : Type} [CommRing B] (matrixDef_160 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => matrixDef_160 u
  | j + 2 => g * matrixDef_160 (idealSumDef matrixDef_160 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (matrixDef_160 g * idealSumDef matrixDef_160 g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixDef_160 : Derivation K B B) (g polynomial_rings_lt_lem_158 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-polynomial_rings_lt_lem_158) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * idealSumDef matrixDef_160 g u j
def mvpolyPolyDerivDef_46 (p : ℕ) (K : Type) [CommRing K] : Derivation K (CoreArithmeticNs626 K) (CoreArithmeticNs626 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (CoreArithmeticNs626 K) (CoreArithmeticNs626 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : CoreArithmeticNs626 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (CoreArithmeticNs626 K) (CoreArithmeticNs626 K))

def IsWittMvpolyPolyExistsPred60 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (complexAnalyticDef_128 a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (complexAnalyticDef_128 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) f).coeff 0 = mvpolyPolyDef_518 K (MvPolynomial.map wittPrimeDef_28 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) f).coeff 1 =
      ∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 f) ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittPrimeDef_28 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : PolynomialRingsBoxNs2 a N IsNormExistsPred56
  data : ∃ (α β : K) (lam : ArtinGaloisNs1316 K), DerivIrredStruct a N (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) α β lam
  mvpoly_poly_fld_10 : MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (complexAnalyticDef_128 a) (p * (a * N))
  abelianHeightsDef_260 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1 =
      ∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)) ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0
  discrDef_14 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 IsNormExistsPred56) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 (mvpolyPolyMvpolyDef_416 IsNormExistsPred56))

def IsWittMvpolyPolyExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N IsNormExistsPred56 C0 →
  ∃ b : K[X][X], CoreArithmeticNs448 p a N (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) b (mvpolyPolyMvpolyDef_374 C0)
    (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))))

def IsWittMvpolyPolyLtPred24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N IsNormExistsPred56 C0 → 12 * a * N ^ 2 < p →
  CoreArithmeticNs448 p a N (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) b (mvpolyPolyMvpolyDef_374 C0)
    (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) →
  ∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X],
    CoreArithmeticNs42 p (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) b (mvpolyPolyMvpolyDef_374 C0)
      (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) q qs core_arithmetic_eq_lem_856 R R' →
    CoreArithmeticNs3798 p a N (linear_recurrence_eq_lem_486 p N : ℤ) R R' → ConvexMeasureNs1494 a (PolynomialRingsNs1498 p a N : ℕ) q → ConvexMeasureNs1494 a ((PolynomialRingsNs1498 p a N : ℤ) - (a + 1) * p) qs →
    ConvexMeasureNs1494 a ((PolynomialRingsNs1498 p a N : ℤ) - 2 * p) core_arithmetic_eq_lem_856 →
    (ComplexAnalyticNs62 p a N q qs core_arithmetic_eq_lem_856).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (PolynomialRingsNs1498 p a N) ∧
    mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2]
            (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) ^ p * ComplexAnalyticNs62 p a N q qs core_arithmetic_eq_lem_856 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (PolynomialRingsNs1498 p a N + linear_recurrence_eq_lem_486 p N), mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 →
      linearRecurrenceDef_156 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        linearRecurrenceDef_156 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (PolynomialRingsNs120 p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (ComplexAnalyticNs62 p a N q qs core_arithmetic_eq_lem_856) ≠ 0

def CoreArithmeticNs2592 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (matrixDef_160 : Derivation K B B) (g polynomial_rings_lt_lem_158 abelianHeightsDef_260 : B), g ≠ 0 → matrixDef_160 polynomial_rings_lt_lem_158 = g → matrixDef_160 abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * g) →
  (∀ c u : B, matrixDef_160 c = 0 → proj p matrixDef_160 g polynomial_rings_lt_lem_158 (c * u) = c * proj p matrixDef_160 g polynomial_rings_lt_lem_158 u) ∧
  (∀ u v : B, proj p matrixDef_160 g polynomial_rings_lt_lem_158 (u + v) = proj p matrixDef_160 g polynomial_rings_lt_lem_158 u + proj p matrixDef_160 g polynomial_rings_lt_lem_158 v) ∧
  (∀ u : B, proj p matrixDef_160 g polynomial_rings_lt_lem_158 u - g ^ (2 * p) * u ∈ Ideal.span {polynomial_rings_lt_lem_158}) ∧
  (∀ E : B, proj p matrixDef_160 g polynomial_rings_lt_lem_158 (polynomial_rings_lt_lem_158 * E) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} ∧ proj p matrixDef_160 g polynomial_rings_lt_lem_158 (abelianHeightsDef_260 * E) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260})

def IsWeightedHomogPrimeEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g polynomial_rings_lt_lem_158 u : CoreArithmeticNs626 K),
  g.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_388 a p v : ℤ)) eg → polynomial_rings_lt_lem_158.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_388 a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (mvpolyPolyDef_388 a p v : ℤ)) e →
  (proj p (mvpolyPolyDerivDef_46 p K) g polynomial_rings_lt_lem_158 u).IsWeightedHomogeneous (fun v => (mvpolyPolyDef_388 a p v : ℤ)) (e + 2 * p * eg)

def MvpolyPolyWeightedHomogStruct : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def MvpolyPolyStruct76 : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def IsWittSubspaceEqPred648 : Prop := WittSubspaceStruct126 → MatrixCoeffNatDegStruct → TensorLiouvilleNs20 → PrimeStruct2 → DerivPrimeStruct → DerivPrimeStruct2 → PrimeStruct8 → PrimeStruct28 → IsWittMvpolyPolyExistsPred60 → IsWittMvpolyPolyExistsPred2 → IsWittMvpolyPolyLtPred24 → CoreArithmeticNs2592 → IsWeightedHomogPrimeEqPred → MvpolyPolyWeightedHomogStruct → MvpolyPolyStruct76 → IsWittMvpolyPolyLtPred18

theorem witt_subspace_prop_lem_860 (h0 : WittSubspaceStruct126) (h_deriv_hyp_28 : MatrixCoeffNatDegStruct) (h1 : TensorLiouvilleNs20) (h2 : PrimeStruct2) (h3 : DerivPrimeStruct) (h4 : DerivPrimeStruct2) (h5 : PrimeStruct8) (core_arithmetic_eq_lem_23628 : PrimeStruct28) (h7 : IsWittMvpolyPolyExistsPred60)
    (h_dvd_hyp_98 : IsWittMvpolyPolyExistsPred2) (h_eq_hyp_32 : IsWittMvpolyPolyLtPred24) (h_step_hyp_48100 : CoreArithmeticNs2592) (h_step_hyp_52850 : IsWeightedHomogPrimeEqPred) (h_step_hyp_13094 : MvpolyPolyWeightedHomogStruct) (h_step_hyp_47008 : MvpolyPolyStruct76) (h12 : IsWittSubspaceEqPred648) : IsWittMvpolyPolyLtPred18 :=
  h12 h0 h_deriv_hyp_28 h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_52850 h_step_hyp_13094 h_step_hyp_47008

end Arithmetic2.D
