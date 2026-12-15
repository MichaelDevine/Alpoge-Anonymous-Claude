import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.PolyOver
import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open ArtinGaloisNs790 CoreArithmeticNs1168.K PolynomialRingsNs410 Module NumberField CoreArithmeticNs2522 CoreArithmeticNs2522.RelativeForm
open Arithmetic2.AbelianHeights (AbelianVariety AbelianHeightsNs168)
open Arithmetic2.AbelianHeights.RelativeForm (CombinatoricsGraphNs30 ConvexMeasureFixedNs IsArtinGaloisExistsPred326 IsImage ArtinGaloisStruct12 IsSumExistsPred120 WittSubspaceNs884)
def convex_measure_le_lem_54 (G : ℕ) : ℕ := 4 * (wittSubspaceDef_174 G 4).factorial
def IsDiscrFinrankLogNeZeroPred : Prop := ∀ [Algebra Q ℂ] (K L : Ground) [NumberField K] [NumberField L] (A : AbelianVariety K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), CombinatoricsGraphNs30 A L W ι G δ n → A.dim ≠ 0 → ∀ (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim) (H : ℝ), m.Regular2 →
    Arithmetic2.AbelianHeights.Neron.IsAbelianHeightsEqPred10 m H → WittSubspaceNs884 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def IsPrimeExistsPred98 : Prop := ConvexMeasureNs106 fun {K _ A _} c => ∃ (s : CoreArithmeticNs1540 c) (z : WittSubspaceNs800 (8 * A.dim) (convex_measure_le_lem_54 (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : CoreArithmeticNs92 K) (p : ℕ), p.Prime → ¬ p ∣ convex_measure_le_lem_54 (8 * A.dim) →
    (∀ (n : ℕ) (P : CoreArithmeticNs1034 A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def IsPrimeSpectrumIdealDiscrLePred2 : Prop := ∀ (K L : Ground) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    AbelianVariety.IsInertiaAt w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def IsLogHeightFinrankLogExistsPred : Prop := IsAbelianHeightsNeZeroPred72 fun G _ L _ z => ∀ f, MatrixLinearNs220 z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ absDef_436 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ IsSumExistsPred120 (matrixDef_636 z.Ω) n ∧
    ∃ u₀ l Φ, Arithmetic2.AbelianHeights.RelativeForm.PolynomialRingsNs504 (matrixDef_636 z.Ω) f L (wittSubspaceDef_174 G 4) n u₀ l Φ
def IsLogNeZeroPred6 : Prop := IsMatrixLinearEqPred320 fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.points_2 (ArtinGaloisStruct12 K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, ConvexMeasureFixedNs σ s.k → (∀ b, ∃ b', IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ b b') ∧
      (∀ b b' c c', IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ b b' → IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ c c' → IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ b b' → IsImage (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', IsImage σ a a' → IsArtinGaloisExistsPred326 (matrixDef_636 s.W) σ (up a) (up a')
def IsPolynomialRingsExistsPred364 : Prop := IsMatrixLinearEqPred320 fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → MatrixLinearNs220 s.W f → Arithmetic2.AbelianHeights.RelativeForm.WittSubspaceStruct6 (matrixDef_636 s.W) (8 * A.dim) → IsSumExistsPred120 (matrixDef_636 s.W) n →
    (∃ u₀ l Φ, Arithmetic2.AbelianHeights.RelativeForm.PolynomialRingsNs504 (matrixDef_636 s.W) f s.k (wittSubspaceDef_174 (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (CombinatoricsGraphNs30 A s.k (V (Fin (8 * A.dim))) (MatrixLinearNs1568 (Fin (8 * A.dim)) 4) (8 * A.dim) (wittSubspaceDef_174 (8 * A.dim) 4) n)
def MvpolyPolyStruct108 : Prop := IsDiscrFinrankLogNeZeroPred → Poly.HeightGap → Poly.OverGround

end CanonicalHeights
