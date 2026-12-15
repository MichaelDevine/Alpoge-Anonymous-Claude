import Proofs.ConvexMeasure.CoreArithmeticNs3214Size

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214

def suppCoeffDef {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def IsMatrixBijNormLePred : Prop := ∀ r : ℕ, Function.Bijective (suppCoeffDef (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪suppCoeffDef Y, suppCoeffDef Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖suppCoeffDef (Y * Z)‖ ≤ ‖suppCoeffDef Y‖ * ‖suppCoeffDef Z‖ ∧ ‖suppCoeffDef Yᴴ‖ = ‖suppCoeffDef Y‖ ∧
    ‖suppCoeffDef (Y * Z)‖ ^ 2 = ∑ j, matrixNormSumDef (Y *ᵥ fun i => Z i j) ∧ (∀ β, matrixNormSumDef (Y *ᵥ β) ≤ ‖suppCoeffDef Y‖ ^ 2 * matrixNormSumDef β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖suppCoeffDef Y‖ ≤ r * a

def LinIndepSubmoduleMatrixStruct2 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < matrixDetDef_84 x ↔ LinearIndependent ℂ x) ∧ 0 ≤ matrixDetDef_84 x ∧ matrixDetDef_84 x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, matrixDetDef_84 (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * matrixDetDef_84 x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ matrixDetDef_84 x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < matrixDetDef_84 x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = matrixDetDef_84 x)

def IsMatrixNormLePred : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), TorusFourierNs6 T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖suppCoeffDef T‖ ≤ 1 →
    ‖suppCoeffDef (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖suppCoeffDef T‖ ^ 4) * ‖suppCoeffDef N‖ ^ 2 - ‖suppCoeffDef (Tᴴ * N - N * Tᴴ)‖ ^ 2

def IsSubmoduleMatrixNormExistsPred : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => suppCoeffDef (N a)) →
  suppCoeffDef T ∈ Submodule.span ℂ (Set.range fun a => suppCoeffDef (N a)) → c * ‖suppCoeffDef T‖ ^ 2 ≤ ∑ a, ‖suppCoeffDef (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def ConvexMeasureNs1350 : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  TorusFourierNs6 T U V ε → (∀ a, Commute T (N a) ∧ ‖suppCoeffDef (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖suppCoeffDef T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪suppCoeffDef (N a), suppCoeffDef (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖suppCoeffDef (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖suppCoeffDef T‖ ^ 4)) ≤ matrixDetDef_84 fun b => suppCoeffDef (x b)

def IsMatrixDetExpEventuallyPred : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → IsEuclidExpNormEventuallyPred Ψ t₀ κ

def IsMatrixDetNormLtPred : Prop := ∀ (n d r : ℕ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixStruct64 d r θ →
  ∀ (p : ℕ) (Φ : ℂ → MatrixLinearNs2040 n) (ξ : Fin p → ℂ → MatrixLinearNs2040 n) (η : MatrixLinearNs2040 n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    MatrixLinearStruct96 d Φ t₀ → IsSmoothForm (Φ t₀) → (∀ a, MatrixLinearStruct96 d (ξ a) t₀) → IsHasDerivCoeffEqPred Φ η t₀ →
    0 < matrixDetDef_84 (fun a => suppCoeffDef (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖suppCoeffDef (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪suppCoeffDef (N a), suppCoeffDef (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = matrixDetDef_84 (fun a => suppCoeffDef (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖suppCoeffDef ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      IsEuclidExpNormEventuallyPred (fun t => matrixDetDef_84 fun a => suppCoeffDef (θ (Φ t) (ξ a t))) t₀ κ

def IsMatrixTendstoEqPred : Prop := ∀ (n d r : ℕ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixStruct64 d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ val_fld_48 : T → MatrixLinearNs2040 n) (F η η' : MatrixLinearNs2040 n), IsSmoothForm F → IsTendstoCoeffEventuallyPred d l Φ F →
    IsTendstoCoeffEventuallyPred d l ξ η → IsTendstoCoeffEventuallyPred d l val_fld_48 η' →
      Tendsto (fun t => ⟪suppCoeffDef (θ (Φ t) (ξ t)), suppCoeffDef (θ (Φ t) (val_fld_48 t))⟫_ℂ) l (𝓝 ⟪suppCoeffDef (θ F η), suppCoeffDef (θ F η')⟫_ℂ)

def IsMatrixExistsPred132 : Prop := ∀ (n d r : ℕ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), MatrixStruct64 d r θ →
  ∃ c, ContSuppStruct d r c fun F => suppCoeffDef ∘ₗ θ F

def IsNormLePred12 : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), IsEuclidExpNormEventuallyPred Ψ t κ → IsEuclidExpNormEventuallyPred W t κ' →
    IsEuclidExpNormEventuallyPred (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), IsEuclidExpNormEventuallyPred Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    IsEuclidExpNormEventuallyPred (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def IsContNormLePred : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → IsEuclidExpNormEventuallyPred Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → IsEuclidExpNormEventuallyPred Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def IsDiffOnDiffCoeffLePred (d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → MatrixLinearNs2040 n) (η : MatrixLinearNs2040 n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsForm d (Φ s)) →
    t ∈ Metric.ball t₀ R → IsHasDerivCoeffEqPred Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def IsEuclidEqPred : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  ContSuppStruct d r c θ → IsDiffOnDiffCoeffLePred d r c θ

def IsEuclidDiffMatrixLePred : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  ContSuppStruct d r c θ → IsDiffOnDiffCoeffLePred d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : MatrixLinearNs2040 n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → IsForm d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def ArtinGaloisNs10 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  ContSuppStruct d r c θ → IsDiffOnDiffCoeffLePred d r c θ → ∀ (F ξ val_fld_48 : MatrixLinearNs2040 n) (g : GL (Fin n) ℂ), IsForm d F → ξ.IsHomogeneous d →
    val_fld_48.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val val_fld_48)⟫_ℂ = ⟪θ F ξ, θ F val_fld_48⟫_ℂ

def IsPolynomialRingsPropPred2 : Prop := ∀ (n d : ℕ) (Φ : ℕ → MatrixLinearNs2040 n) (g : ℕ → GL (Fin n) ℂ) (F G : MatrixLinearNs2040 n), 3 ≤ d → IsSmoothForm F →
  IsSmoothForm G → IsTendstoCoeffEventuallyPred d atTop Φ F → IsTendstoCoeffEventuallyPred d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : MatrixLinearNs2040 n → MatrixLinearNs2040 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : MatrixLinearNs2040 n), 1 ≤ d →
  ContSuppStruct d r c θ → IsForm d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : MatrixLinearNs2040 n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def IsLogNormExistsPred2 : Prop := ∀ (n d : ℕ) (F : MatrixLinearNs2040 n), 3 ≤ d → IsForm d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → MatrixLinearNs2040 n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), IsDisc d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure ConvexMeasureNs1754 : Prop where
  artinGaloisDef_144 : CoreArithmeticNs498
  PolynomialRingsNs1186 : MatrixLinearStruct254
  MatrixLinearNs1124 : InjStruct68
  PolynomialRingsNs2176 : MatrixLinearStruct124
  MatrixLinearNs1284 : MatrixLinearStruct292
  PolynomialRingsNs692 : MatrixLinearStruct206
  PolynomialRingsNs1472 : PlaquetteModels
  PolynomialRingsNs1754 : IsNormExistsPred74
  CoreArithmeticNs2980 : CoreArithmeticNs498 → MatrixLinearStruct254 → InjStruct68 → MatrixLinearStruct124 → MatrixLinearStruct292 → MatrixLinearStruct206 → PlaquetteModels → IsNormExistsPred74 → IsConvexMeasureExistsPred10
  CoreArithmeticNs3954 : SurjNormStruct2
  G2 : SurjNormStruct
  PolynomialRingsNs244 : WittSubspaceNs56
  BinaryPolynomial : WittSubspaceNs56 → MatrixLinearStruct110
  MatrixLinearNs1854 : WittSubspaceNs56 → NormStruct4
  CoreArithmeticNs1156 : WittSubspaceNs56 → NormStruct22
  PolynomialRingsNs498 : IsTendstoCoeffNormIffPred
  A1 : IsTendstoCoeffNormIffPred → IsNormExistsPred
  A2 : IsArtinGaloisIffPred110
  MatrixLinearNs2338 : IsTendstoCoeffNormIffPred → IsArtinGaloisIffPred110 → IsDerivNormExistsPred2
  MatrixLinearNs224 : IsTendstoCoeffNormIffPred → IsArtinGaloisIffPred110 → IsConvexMeasureExistsPred134
  PolynomialRingsNs1828 : MvpolyPolyMatrixStruct4
  ArtinGaloisNs1548 : IsTendstoCoeffNormIffPred → MvpolyPolyMatrixStruct4 → IsMatrixTendstoEqPred2
  PolynomialRingsNs2220 : IsDerivNormExistsPred2 → IsDerivTotDegNormExistsPred
  K1 : CoreArithmeticNs134
  K2 : CoreArithmeticNs134 → IsDerivSumEqPred
  PolynomialRingsNs1298 : CoreArithmeticNs134 → IsDerivSumEqPred → IsConvexMeasureEqPred106
  MatrixLinearNs2844 : CoreArithmeticNs134 → IsDerivEqZeroPred6
  CoreArithmeticNs3744 : PolynomialRingsNs106
  E2 : CoreArithmeticNs134 → IsProdEqZeroPred2
  PolynomialRingsNs606 : CoreArithmeticNs134 → AbelianHeightsNs18
  CoreArithmeticNs2568 : CoreArithmeticNs134 → PolynomialRingsNs106 → IsProdEqZeroPred2 → AbelianHeightsNs18 → IsNormSumLePred10
  ArtinGaloisNs896 : CoreArithmeticNs134 → IsDerivSumEqPred → IsConvexMeasureEqPred106 → IsDerivTotDegNormExistsPred → IsNormSumLePred10 → IsConvexMeasureLePred20
  E6 : CoreArithmeticNs134 → IsTendstoCoeffNormIffPred → Uniform2
  E7 : CoreArithmeticNs134 → IsConvexMeasureEqPred106 → SurjNormStruct2 → SurjNormStruct → IsConvexMeasureExistsPred50
  WittSubspaceWeightNs10 : CoreArithmeticNs134 → CoreArithmeticNs498 → IsTendstoCoeffNormIffPred → IsDerivExistsPred18
  N2 : CoreArithmeticNs134 → CoreArithmeticNs498 → IsDerivExistsPred18 → Closed2
  T1 : IsDerivEqZeroPred6 → IsArtinGaloisIffPred110 → Closed2 → ConvexMeasureNs86
  MatrixLinearNs352 : MatrixLinearStruct110 → NormStruct4 → NormStruct22 → Frames2
  PolynomialRingsNs1402 : IsConvexMeasureExistsPred10 → IsConvexMeasureEqPred106 → IsDerivEqZeroPred6 → IsConvexMeasureLePred20 → Uniform2 → IsConvexMeasureExistsPred50 → ConvexMeasureNs86 → Frames2 → IsTendstoCoeffNormIffPred →
    IsDerivNormExistsPred2 → IsConvexMeasureExistsPred134 → IsMatrixExistsPred206
  M0 : IsMatrixBijNormLePred
  MatrixLinearNs328 : LinIndepSubmoduleMatrixStruct2
  M2 : IsMatrixBijNormLePred → IsMatrixNormLePred
  LinearRecurrenceNs110 : IsMatrixBijNormLePred → IsSubmoduleMatrixNormExistsPred
  MatrixLinearNs2616 : IsMatrixBijNormLePred → LinIndepSubmoduleMatrixStruct2 → IsMatrixNormLePred → ConvexMeasureNs1350
  MatrixLinearNs228 : IsMatrixDetExpEventuallyPred
  MatrixLinearNs1010 : IsMatrixBijNormLePred → IsTendstoCoeffNormIffPred → IsNormExistsPred → ConvexMeasureNs1350 → IsMatrixDetExpEventuallyPred → IsMatrixDetNormLtPred
  CoreArithmeticNs3696 : IsMatrixBijNormLePred → IsTendstoCoeffNormIffPred → IsNormExistsPred → IsMatrixTendstoEqPred
  SchemesCurvesNs582 : IsMatrixBijNormLePred → IsTendstoCoeffNormIffPred → LinIndepSubmoduleMatrixStruct2 → IsSubmoduleMatrixNormExistsPred → IsMatrixDetNormLtPred → IsMatrixTendstoEqPred → IsMatrixExistsPred132
  S0 : IsNormLePred12
  S1 : IsNormLePred12 → IsContNormLePred
  CoreArithmeticNs2740 : IsNormLePred12 → Liouville
  MatrixLinearNs2454 : IsTendstoCoeffNormIffPred → IsContNormLePred → IsEuclidEqPred
  PolynomialRingsNs136 : IsTendstoCoeffNormIffPred → IsDerivNormExistsPred2 → MvpolyPolyMatrixStruct4 → IsMatrixTendstoEqPred2 → Liouville → IsEuclidDiffMatrixLePred
  MatrixLinearNs1934 : MvpolyPolyMatrixStruct4 → IsEuclidDiffMatrixLePred → ArtinGaloisNs10
  ArtinGaloisNs2390 : IsTendstoCoeffNormIffPred → IsDerivNormExistsPred2 → MvpolyPolyMatrixStruct4 → IsMatrixTendstoEqPred2 → IsPolynomialRingsPropPred2
  PolynomialRingsNs1328 : IsTendstoCoeffNormIffPred → IsDerivNormExistsPred2 → Lift
  ArtinGaloisNs3142 : IsTendstoCoeffNormIffPred → IsDerivNormExistsPred2 → MvpolyPolyMatrixStruct4 → IsMatrixTendstoEqPred2 → IsPolynomialRingsPropPred2 → Lift → MatrixLinearNs206 → IsLogNormExistsPred2
  val_fld_5132 : IsTendstoCoeffNormIffPred → MvpolyPolyMatrixStruct4 → IsPolynomialRingsPropPred2 → IsLogNormExistsPred2 → Hyperbolic

theorem ConvexMeasureNs1754.artinGaloisDef_8 (R : ConvexMeasureNs1754) : MatrixLinearNs206 := by
  intro n d hd
  have hO := R.MatrixLinearNs2338 R.PolynomialRingsNs498 R.A2
  have hB := R.K2 R.K1
  have hK := R.PolynomialRingsNs1298 R.K1 hB
  have hS := R.MatrixLinearNs2844 R.K1
  have hL := R.A1 R.PolynomialRingsNs498
  obtain ⟨r, θ, hθ⟩ := R.PolynomialRingsNs1402 (R.CoreArithmeticNs2980 R.artinGaloisDef_144 R.PolynomialRingsNs1186 R.MatrixLinearNs1124 R.PolynomialRingsNs2176 R.MatrixLinearNs1284 R.PolynomialRingsNs692 R.PolynomialRingsNs1472 R.PolynomialRingsNs1754) hK hS
    (R.ArtinGaloisNs896 R.K1 hB hK (R.PolynomialRingsNs2220 hO) (R.CoreArithmeticNs2568 R.K1 R.CoreArithmeticNs3744 (R.E2 R.K1) (R.PolynomialRingsNs606 R.K1))) (R.E6 R.K1 R.PolynomialRingsNs498) (R.E7 R.K1 hK R.CoreArithmeticNs3954 R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.artinGaloisDef_144 (R.WittSubspaceWeightNs10 R.K1 R.artinGaloisDef_144 R.PolynomialRingsNs498))) (R.MatrixLinearNs352 (R.BinaryPolynomial R.PolynomialRingsNs244) (R.MatrixLinearNs1854 R.PolynomialRingsNs244) (R.CoreArithmeticNs1156 R.PolynomialRingsNs244)) R.PolynomialRingsNs498 hO
    (R.MatrixLinearNs224 R.PolynomialRingsNs498 R.A2) n d hd
  obtain ⟨c, hc⟩ := R.SchemesCurvesNs582 R.M0 R.PolynomialRingsNs498 R.MatrixLinearNs328 (R.LinearRecurrenceNs110 R.M0) (R.MatrixLinearNs1010 R.M0 R.PolynomialRingsNs498 hL (R.MatrixLinearNs2616 R.M0 R.MatrixLinearNs328 (R.M2 R.M0)) R.MatrixLinearNs228)
    (R.CoreArithmeticNs3696 R.M0 R.PolynomialRingsNs498 hL) n d r θ hθ
  have h4 := R.MatrixLinearNs2454 R.PolynomialRingsNs498 (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.MatrixLinearNs1934 R.PolynomialRingsNs1828 (R.PolynomialRingsNs136 R.PolynomialRingsNs498 hO R.PolynomialRingsNs1828 (R.ArtinGaloisNs1548 R.PolynomialRingsNs498 R.PolynomialRingsNs1828) (R.CoreArithmeticNs2740 R.S0)) n d r c _ (by omega) hc h4⟩

theorem ConvexMeasureNs1754.core_arithmetic_eq_lem_24464 (R : ConvexMeasureNs1754) : Hyperbolic :=
  have hO := R.MatrixLinearNs2338 R.PolynomialRingsNs498 R.A2
  have hF := R.ArtinGaloisNs1548 R.PolynomialRingsNs498 R.PolynomialRingsNs1828
  have hP := R.ArtinGaloisNs2390 R.PolynomialRingsNs498 hO R.PolynomialRingsNs1828 hF
  R.val_fld_5132 R.PolynomialRingsNs498 R.PolynomialRingsNs1828 hP (R.ArtinGaloisNs3142 R.PolynomialRingsNs498 hO R.PolynomialRingsNs1828 hF hP (R.PolynomialRingsNs1328 R.PolynomialRingsNs498 hO) R.artinGaloisDef_8)

end SmoothHypersurfaces.CoreArithmeticNs3214
