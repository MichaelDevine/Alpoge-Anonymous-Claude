import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs134
import Proofs.CoreArithmetic.AllDegreesMvpolyPolyCoeff

noncomputable section
namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial PlacedTensorLiouville IsDedekindDomain Module
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open D (linearRecurrenceDef_156)
open WittSubspaceNs70 (logHeightFinrankDef_2)
open AllDegreesForm (finrankLogDef_14 logNorm IsWittSubspaceNeZeroPred20)
open PlaneModel (AlgebraicNumbers CoreArithmeticNs2430 value_2)

def idealNormIdealFinrankDef {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ArtinGaloisNs80 : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Data2 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → linearRecurrenceDef_156 G t s = 0 →
  ∃ (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (j : ℕ) (s' : F), WittSubspaceNs8 a N ArtinGaloisNs1534 ∧ Data2 a N 0 (up ArtinGaloisNs1534) ∧
    Irreducible ((up ArtinGaloisNs1534).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    AbelianHeightsNs314 ArtinGaloisNs1534 (ArtinGaloisStruct12 a N 1 ^ 3 * (polynomialRingsDef_30 G + Real.log (l + 1) + finrankLogDef_14 F)) ∧
    linearRecurrenceDef_156 (up ArtinGaloisNs1534) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def CoreArithmeticNs2822 : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  finrankLogDef_14 F + idealNormIdealFinrankDef S ≤ Y →
  ∃ x w u1 core_arithmetic_eq_lem_20322 m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + core_arithmetic_eq_lem_20322 * w ∧
    logHeightFinrankDef_2 x ≤ AbcStatement.ht t + 10 * m * Y ∧ m * logHeightFinrankDef_2 w ≤ AbcStatement.ht t + 10 * m * Y ∧ logHeightFinrankDef_2 u1 ≤ AbcStatement.ht t + 10 * m * Y ∧
    logHeightFinrankDef_2 core_arithmetic_eq_lem_20322 ≤ AbcStatement.ht t + 10 * m * Y ∧ logHeightFinrankDef_2 m0 ≤ 10 * m * Y ∧ AbcStatement.ht t - 1 ≤ logNorm x

def IsFinrankCoeffNatDegExistsPred2 : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, logHeightFinrankDef_2 (A.coeff j) ≤ L) → (∀ j, logHeightFinrankDef_2 (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ logHeightFinrankDef_2 E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def CoreArithmeticNs2724 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → WittSubspaceNs8 a N ArtinGaloisNs1534 → AbelianHeightsNs314 ArtinGaloisNs1534 Λ →
  Irreducible ((up ArtinGaloisNs1534).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ logHeightFinrankDef_2 E ≤ ArtinGaloisStruct12 a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* AlgClosureLoc6 p),
    φ E ≠ 0 → N < p → Irreducible (ArtinGaloisNs1534.map (mapRingHom φ))

def ArtinGaloisNs3078 : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (ArtinGaloisNs1534 : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), WittSubspaceNs8 a N ArtinGaloisNs1534 → Data2 a N l (up ArtinGaloisNs1534) →
  Irreducible ((up ArtinGaloisNs1534).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → AbelianHeightsNs314 ArtinGaloisNs1534 Λ → Real.log (l + 1) ≤ Λ →
  logHeightFinrankDef_2 m0 ≤ Λ → logHeightFinrankDef_2 (z 0) ≤ L → 2 * N * logHeightFinrankDef_2 (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (norm_integral_eq_of_measurable_lem (up ArtinGaloisNs1534) (derivative (up ArtinGaloisNs1534))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (rho a N ArtinGaloisNs1534 m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ logHeightFinrankDef_2 M ≤ ArtinGaloisStruct12 a N 1 ^ 12 * (1 + Λ) + ArtinGaloisStruct12 a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), IsUnit (σ M) → N < p →
      CoreArithmeticNs3170 a N l p (ArtinGaloisNs1534.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def ZetaLSeriesNs : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → IsWittSubspaceNeZeroPred20 F (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_192 a N) Q J) → Data2 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → linearRecurrenceDef_156 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    AbcStatement.ht t ≤ ArtinGaloisStruct12 a N 1 ^ 18 * (Q + 1) * (polynomialRingsDef_30 G + Real.log (l + 1) + finrankLogDef_14 F + idealNormIdealFinrankDef S) + T

def PolynomialRingsNs400 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ArtinGaloisNs2880 (MvPolynomial.map i G) x y →
    ∃ (M : PlaneModel.ArtinGaloisNs80 K δ ((δ + 2) ^ 22 * (H + finrankLogDef_14 K))) (C : CoreArithmeticNs2430 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ logHeightFinrankDef_2 a₀ ≤ (δ + 2) ^ 22 * (H + finrankLogDef_14 K) ∧ C.t = x - κ * y ∧
      M.ArtinGaloisNs1996 i C (algebraMap AlgebraicNumbers Ω (i a₀) * y) ∧ WittSubspaceNs134 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value_2 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def AbelianHeightsNs488 : Prop := PlaneModel.ArtinGaloisNs3092 → PlaneModel.ArtinGaloisStruct512 → PlaneModel.ArtinGaloisStruct124 → PolynomialRingsNs400 →
  CardNatDegStruct → PolynomialRingsNs1190 → ZetaLSeriesNs → MvpolyPolyCoeffStruct10 → Siegel

end Arithmetic2.IntegralPoints.AllDegrees
