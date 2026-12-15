import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436
import Proofs.PolynomialRings.CoreArithmeticNs1418PolynomialRings1176
import Proofs.AbelianHeights.NMatrixAbsExists
import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 Matrix Complex MvPolynomial
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 sumDef_598)
open MatrixLinearNs2372.N (IsMatrixAbsExistsPred18 zmodZmodDef)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs56 matrix_linear_le_lem_32)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ContainsSpecialLinear (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => absDef_436 (E k R) (E k R)

def tac_step_4 (M : ℕ) (c : Fin g → MatrixLinearNs1568 g M) (τ : ArtinGaloisNs1088 g) : ℂ :=
  (of fun j a => sumDef_598 τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure CoreArithmeticNs3170 (g M b : ℕ) : Prop where
  low : absDef_436 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  polynomial_rings_prop_lem_952 : ConvexMeasureCellNs8 g M (IsCoreArithmeticIffPred24 g M)
  galois_mem_lem_4 : IsMatrixLinearExistsPred524 g M
  as : IsMatrixLinearExistsPred248 g M
  red : (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, IsMatrixAbsExistsPred18 (arithmeticAction γ.1 τ)) ∧ (∀ τ : ArtinGaloisNs1088 g, IsMatrixAbsExistsPred18 τ → CombinatoricsGraphNs10 (1 / zmodZmodDef g) τ) ∧ zmodZmodDef g ≤ b
  base : Base g M (1 / N.zmodZmodDef g) (IsCoreArithmeticIffPred24 g M)
  decay : ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) ∧ (∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ b) ∧
    ∀ T ∈ IsCoreArithmeticIffPred24 g M, ‖∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M) (y : MatrixLinearNs1568 g M → k), ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  witt_subspace_eq_lem_578 : ∀ c : Option (Option (complexAnalyticDef_106 g)) → MatrixLinearNs1568 g M, ∃ P : MvPolynomial (Option (Option (complexAnalyticDef_106 g))) ℤ, P ≠ 0 ∧ CurveReduction.MatrixLinearNs1270 P b (2 ^ b) ∧
    ∀ τ ∈ absDef_314 g, ∀ s : ℂ, aeval (fun i => s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (c i)) P = 0
  PrimeStruct136 : ∀ (e : Fin g → MatrixLinearNs1568 g M) (c : Option (complexAnalyticDef_106 g) → MatrixLinearNs1568 g M), ∃ P : MvPolynomial (Option (Option (complexAnalyticDef_106 g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ absDef_314 g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * tac_step_4 M e τ) fun i => s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (c i)) P = 0
def IsAbelianHeightsLtPred4 : Prop := ∀ g M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → CoreArithmeticNs3170 g M (E 20 M)

def MatrixLinearNs1524 (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔩 τ →
  SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N → ∃ v : PlacedSiteTensor g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A)) * Y).trace = 0
def IsArtinGaloisExistsPred138 (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ absDef_314 g, PolynomialRingsDegreesNs ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), ConvexMeasureNs1540 𝔥 τ ∧ finrankDef_12 𝔥 τ = sd τ ∧ SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧ N ≤ b * d ^ b
def IsCardAbsExistsPred4 (g M : ℕ) (𝔉 : ArtinGaloisNs1088 g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (ArtinGaloisNs1088 g)), 0 < e →
  IsMvpolyPolyAbsExistsPred30 Set.univ M δ V → ∀ (T : ℝ) (S : Finset (ArtinGaloisNs1088 g)) (v : ArtinGaloisNs1088 g → PlacedSiteTensor g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ),
      ArtinGaloisNs2220 τ ∧ ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ WittSubspacePointsNs4 (w t) (τ t)
def IsMvpolyPolyTotDegExistsPred28 : Prop := ∀ g M 𝒯 (𝔉 : ArtinGaloisNs1088 g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), ConvexMeasureCellNs8 g M 𝒯 → IsMatrixLinearExistsPred524 g M → IsMatrixLinearExistsPred248 g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, 𝔉 (arithmeticAction γ.1 τ)) → (∀ τ, 𝔉 τ → CombinatoricsGraphNs10 c τ) →
  MatrixLinearNs1524 g c b → IsArtinGaloisExistsPred138 g M b → IsCardAbsExistsPred4 g M 𝔉 C →
    ConvexMeasureNs48 g M (fun δ e => (absDef_436 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def IsAbelianHeightsLePred70 : Prop := ∀ g (c : ℝ) R, ContainsSpecialLinear R → g ≤ R → 0 < c → c⁻¹ ≤ R → MatrixLinearNs1524 g c (E 12 R)

def polynomial_rings_eq_lem_2 (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def polynomialRingsDef_766 (v : complexAnalyticDef_90 g) (i j : Fin g) : ℝ := (sym v i j).im
def ConvexMeasureNs1340 (g : ℕ) : Set (complexAnalyticDef_90 g) := {v | (∀ i, 1 < polynomial_rings_eq_lem_2 g * polynomialRingsDef_766 v i i) ∧ (∀ i j, |polynomialRingsDef_766 v i j| < polynomial_rings_eq_lem_2 g * polynomialRingsDef_766 v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, polynomialRingsDef_766 v i i * m i ^ 2 < polynomial_rings_eq_lem_2 g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def normSumDef_16 (v Δ : complexAnalyticDef_90 g) : ℝ := ∑ p : complexAnalyticDef_106 g, ‖Δ p‖ / min (polynomialRingsDef_766 v p.1.1 p.1.1) (polynomialRingsDef_766 v p.1.2 p.1.2) ^ 2
def WittSubspaceNs282 (w : complexAnalyticDef_90 g → ℝ) (f : complexAnalyticDef_90 g → ℂ) : Prop :=
  ∀ v ∈ ConvexMeasureNs1340 g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * normSumDef_16 v Δ
def CoreArithmeticNs226 {ν : Type} (φ : ν → complexAnalyticDef_90 g → ℂ) (b : ℕ) (f : complexAnalyticDef_90 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ ConvexMeasureNs1340 g, f v = eval (fun a => φ a v) P
structure AbelianHeightsStruct182 (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → complexAnalyticDef_90 g → ℂ) (ψ : complexAnalyticDef_90 g → complexAnalyticDef_90 g) (δ : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g)
    (G : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ) (s : complexAnalyticDef_90 g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  matrix_linear_eq_lem_6810 : ∀ a, AnalyticOnNhd ℂ (φ a) (ConvexMeasureNs1340 g)
  small : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ ConvexMeasureNs1340 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  tac_step_34 : ∀ a k, CoreArithmeticNs226 φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ, (∀ i j, CoreArithmeticNs226 φ b fun v => Ω v i j) ∧
    ∀ v ∈ ConvexMeasureNs1340 g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ ConvexMeasureNs1340 g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  IsMvpolyPolyCardExistsPred10 : ∀ i j, WittSubspaceNs282 (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : AbelianHeightsNs14 g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (complexAnalyticDef_106 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ ConvexMeasureNs1340 g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : ∀ c, ∃ a, ∀ v ∈ ConvexMeasureNs1340 g, s v ≠ 0 ∧ φ a v = s v * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c
def AbelianHeightsStruct176 (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → complexAnalyticDef_90 g → ℂ), ∃ ψ δ G s, AbelianHeightsStruct182 M b φ ψ δ G s
def IsAbelianHeightsEqPred984 : Prop := ∀ g M b, CoreArithmeticNs3170 g M b → AbelianHeightsStruct176 g M (E 2 b)
def ContInjCardStruct (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 I)) (K : MatrixLinearNs2726.ArtinGaloisNs950 14)
  (τ : (I → ℝ) → ArtinGaloisNs1088 g) (s : polynomialRingsDef_1176 I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (MatrixLinearNs2726.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ absDef_314 g ∧ s t ≠ 0) ∧
  (∀ p, IsMatrixAbsExistsPred18 p → p ∈ Set.range τ) ∧ (∀ i j, CoreArithmeticNs2090 L b fun t => τ t i j) ∧ ∀ c, CoreArithmeticNs2090 L b fun t => s t * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ t) c
def IsDiffOnDiffCardEqZeroPred : Prop := ∀ g M b, absDef_436 3 (g + 8) ≤ b → AbelianHeightsStruct176 g M b → ContInjCardStruct g M (E 1 b)
def AbelianHeightsStruct110 : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def TensorLiouvilleNs22 : Prop := ∀ g M b, 0 < M → absDef_436 3 (g + 8) ≤ b → ContInjCardStruct g M b →
  IsCardAbsExistsPred4 g M IsMatrixAbsExistsPred18 fun δ e => absDef_436 (16 * g ^ 4 + 27) (δ + e + b)

def MatrixDetCoprimeStruct2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), ContainsSpecialLinear R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), MatrixLinearNs790.IsSubmoduleMatrixAbsExistsPred (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ MatrixLinearNs790.IsMatrixMatrixExistsPred4 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, MatrixLinearNs790.matrixMatrixDef_106 x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, MatrixLinearNs790.matrixMatrixDef_106 x ∈ 𝔫 → (∀ y, MatrixLinearNs790.matrixMatrixDef_106 y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def PolynomialRingsNs962 (g M b : ℕ) : Prop := ∀ c₀ : MatrixLinearNs1568 g M, ∃ 𝓔 : Finset (MvPolynomial (Option (MatrixLinearNs1568 g M)) ℤ),
  (∀ f ∈ 𝓔, CurveReduction.MatrixLinearNs1270 f b (2 ^ b)) ∧ (∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim (ex (1 / (8 * M ^ 2))) (artin_galois_eq_lem_56 M c₀ τ)) f = 0) ∧
  ∀ x : MatrixLinearNs1568 g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, ComplexAnalyticNs108.IsCardExistsPred94 T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 ∧ artin_galois_eq_lem_56 M c₀ τ = x
def PolynomialRingsNs2324 (g M c : ℕ) : Prop := ∀ (τ : ArtinGaloisNs1088 g) k η, ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η →
  ∃ N, MatrixLinearNs1854.CoreArithmeticNs2664 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def MatrixLinearNs514 (g M c : ℕ) : Prop := ∀ (τ : ArtinGaloisNs1088 g) k 𝔫 X, ArtinGaloisNs846 M k τ → CoreArithmeticNs236 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → 𝔫 ≠ ⊥ →
  SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X → ∃ (τ₁ : ArtinGaloisNs1088 g) (k₁ : AlgClosureLoc10), ArtinGaloisNs846 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (submoduleDef_14 τ₁) < Module.finrank ℚ (submoduleDef_14 τ) ∧ ∀ N₁, MatrixLinearNs1854.CoreArithmeticNs2664 τ₁ N₁ → ∃ N, MatrixLinearNs1854.CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def PolynomialRingsNs1464 (g M c : ℕ) : Prop := ∀ (τ : ArtinGaloisNs1088 g) k N, ArtinGaloisNs846 M k τ → MatrixLinearNs1854.CoreArithmeticNs2664 τ N →
  PolynomialRingsNs56 M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    MatrixLinearNs790.IsSubmoduleMatrixAbsExistsPred (matrix_linear_le_lem_32 𝔫) ∧ 𝔫 ≤ submoduleDef_14 τ ∧ ArtinGaloisNs1668 𝔫 τ ∧ SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def IsAbelianHeightsEqPred1150 : Prop := ∀ g M b, CoreArithmeticNs3170 g M b → PolynomialRingsNs2324 g M (E 30 b) ∧ MatrixLinearNs514 g M (E 30 b)
def IsAbelianHeightsEqPred796 : Prop := ∀ g M b, CoreArithmeticNs3170 g M b → ComplexAnalyticNs108.ConvexMeasureSitesNs g M → PolynomialRingsNs962 g M (E 8 b)
def PolynomialRingsNs1342 (g M b : ℕ) : Prop := CoreArithmeticNs3170 g M b ∧ PolynomialRingsNs2324 g M b ∧ PolynomialRingsNs962 g M b
def IsAbelianHeightsEqPred770 : Prop := ∀ g M b, ComplexAnalyticNs108.ConvexMeasureSitesNs g M → PolynomialRingsNs1342 g M b → PolynomialRingsNs1464 g M (E 40 b)
def IsFinrankAbsLePred4 : Prop := ∀ g M b, CoreArithmeticNs3170 g M b → ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 (1 / zmodZmodDef g) τ → ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η →
  ∀ i j, |artinGaloisDef_132 τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def IsAbelianHeightsLePred10 : Prop := ∀ g M b, ContainsSpecialLinear b → g ≤ b → 0 < M → M ≤ b → PolynomialRingsNs2324 g M b → MatrixLinearNs514 g M b → PolynomialRingsNs1464 g M b → IsArtinGaloisExistsPred138 g M (E 3 b)
def IsMatrixLinearEqPred862 : Prop := IsAbelianHeightsLtPred4 → IsMvpolyPolyTotDegExistsPred28 → IsAbelianHeightsLePred70 → IsAbelianHeightsEqPred984 → IsDiffOnDiffCardEqZeroPred → TensorLiouvilleNs22 → IsAbelianHeightsEqPred1150 → IsAbelianHeightsEqPred796 → IsAbelianHeightsEqPred770 → IsAbelianHeightsLePred10 → PolynomialRingsNs966

end CoreArithmeticNs1418
