import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
import Proofs.MatrixLinear.LieMatrixLinearLe
import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

structure AnalyticMatrixStruct (g : CoreArithmeticNs1034) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : IsMultiplicativeSpectrumPoint g →* Matrix p p ℤ
  K : complexAnalyticDef_90 g → Matrix p p ℝ
  H : complexAnalyticDef_90 g → Matrix p p ℝ
  matrix_linear_eq_lem_6810 : IsAnalyticMatrixMatrixEqPred ℝ K g.X ∧ IsAnalyticMatrixMatrixEqPred ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, convexMeasureDef_96 ℝ H v w = H v * convexMeasureDef_96 ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (card_iff_lem_18 (ρ γ))ᵀ * H (complexAnalyticDef_36 γ v) * card_iff_lem_18 (ρ γ) = H v
  submodule_mem_lem_284 : ∀ β, AnalyticOnNhd ℂ β MatrixLinearNs4 → Set.MapsTo β MatrixLinearNs4 g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ MatrixLinearNs4, ∀ i j,
    |H (β u) i j| ≤ C * ackermannBound u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * ackermannBound u ^ c
structure ComplexAnalyticNs30 (D : PolynomialRingsNs280) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ
  cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  artin_galois_prop_lem_1672 : ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (arithmeticAction γ (pt v))) Ω
def ComplexAnalyticNs74 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (M : ℕ) (a : D.core_arithmetic_eq_of_matrix_lem_476 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.core_arithmetic_eq_of_matrix_lem_476 M →* CoreArithmeticNs1920 D.n ℤ)
    (MatrixLinearNs1262 WittSubspaceNs282 : CoreArithmeticNs1920 D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (arithmeticAction γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, MatrixLinearNs1262.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ WittSubspaceNs282.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def IsPolynomialRingsEqPred1216 (P : ∀ (D : PolynomialRingsNs280) (M : ℕ) (g : CoreArithmeticNs1034), (complexAnalyticDef_90 g → IsPolynomialRingsEqPred490 D.n ℝ) → (IsMultiplicativeSpectrumPoint g → D.core_arithmetic_eq_of_matrix_lem_476 M) → (CoreArithmeticNs1920 D.n ℂ → AbelianHeightsNs14 g ℂ) → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D) (M : ℕ) a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂, ComplexAnalyticNs74 c M a ρ MatrixLinearNs1262 WittSubspaceNs282 →
    P D M ⟨Fin c.N, Fin D.n, D.core_arithmetic_eq_of_matrix_lem_476 M, c.Ω, a, ρ, MatrixLinearNs1262, WittSubspaceNs282, D.mvpoly_poly_coeff_ne_zero_lem D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure CombinatoricsGraphNs4 (D : PolynomialRingsNs280) (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (Γ : Set (matrixLinearDef_768 D.n)) (U : MatrixLinearNs1520 D.n) : Prop where
  matrix_linear_eq_zero_lem_1696 : ∀ y ∈ B, D.CoreArithmeticNs236 U y ∧ B ⊆ D.submoduleAbsDef U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → matrixLinearDef_768 D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : CoreArithmeticNs1920 D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def IsDiffExistsPred10 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ComplexAnalyticNs30 D, ∀ M, ∃ a ρ MatrixLinearNs1262 WittSubspaceNs282, ComplexAnalyticNs74 c M a ρ MatrixLinearNs1262 WittSubspaceNs282 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ WittSubspaceNs282 * MatrixLinearNs1262 = 1 ∧ D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = D.mvpoly_poly_coeff_ne_zero_lem D.y₀
def IsMatrixLinearEqPred1564 : Prop := PolynomialRingsNs994 → Lie.IsFinrankClosedConvexExistsPred → Lie.CoreArithmeticNs1244 → IsDiffExistsPred10
def PolynomialRingsNs954 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e)) Γ,
  AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : AnalyticMatrixStruct g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def IsMatrixLinearEqPred1506 : Prop := PolynomialRingsNs994 → CoreArithmeticNs124 → ContStruct10 → IsMvpolyPolyEventuallyPred14 → IsMvpolyPolyDerivEventuallyPred2 → PolynomialRingsNs954
def IsMvpolyPolySumExistsPred16 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e)) Γ,
  AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : AnalyticMatrixStruct g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (IsMultiplicativeSpectrumPoint g)) (c : IsMultiplicativeSpectrumPoint g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (card_iff_lem_18 (R.ρ γ) * b * card_iff_lem_18 (R.ρ γ⁻¹) - b)
def IsMatrixLinearEqPred164 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → PolynomialRingsNs954 → IsMvpolyPolySumExistsPred16
def IsMatrixLinearExistsPred256 : Prop := IsPolynomialRingsEqPred1216 fun D _ g pt π _ => ∃ R : AnalyticMatrixStruct g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def IsMatrixLinearEqPred66 : Prop := CombinatoricsGraphNs1064.IsAnalyticNormExistsPred2 → IsMatrixLinearExistsPred256
def IsMatrixLinearNeZeroPred52 : Prop := IsPolynomialRingsEqPred1216 fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) Γ, AnalyticMvpolyPolyStruct h S Γ → IsConnected S → ∃ U, CombinatoricsGraphNs4 D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def IsMatrixLinearEqPred402 : Prop := IsMvpolyPolyDerivEventuallyPred2 → IsMvpolyPolySumExistsPred16 → IsMatrixLinearExistsPred256 → IsMatrixLinearNeZeroPred52
def IsMatrixLinearEqPred862 : Prop := IsPolynomialRingsEqPred1216 fun D _ g pt π ι => ∀ B (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) U 𝔥 (E : Submodule ℂ (AbelianHeightsNs14 g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  CombinatoricsGraphNs4 D B ((fun γ => (π γ).1) '' Γ) U → IsSubmoduleMatrixMemPred 𝔥 → (∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.finrankDef_12 U (pt v) ≤ Module.finrank ℂ E
def IsMatrixLinearEventuallyPred6 : Prop := ∀ (D : PolynomialRingsNs280) U y t₀, D.ArtinGaloisNs2220 y → t₀ ∈ ball (0 : ℂ) 1 → D.ArtinGaloisNs1668 U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.submoduleAbsDef U (y t₀)) →
  D.ArtinGaloisNs1668 U (y 0) ∧ D.finrankDef_12 U (y 0) = D.finrankDef_12 U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.submoduleAbsDef U (y 0)
def ArtinGaloisStruct8 : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.IsNormAbsExistsPred8) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.ComplexAnalyticNs154 f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def core_arithmetic_eq_lem_10838 : Prop := DiffOnDiffAnalyticStruct → Lie.IsFinrankClosedConvexExistsPred → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → ArtinGaloisStruct8
def IsMatrixDetDerivEqPred : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D) (M k : ℕ) (f : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ArtinGaloisNs1316 M k (f i)) →
  D.ArtinGaloisNs1316 M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def IsMatrixLinearEqPred48 : Prop := N.PolynomialRingsMapsNs → N.IsArtinGaloisExistsPred448 → N.IsAbsExistsPred366 → F.CanonicalHeights → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → ArtinGaloisStruct8 → IsMatrixDetDerivEqPred
def UniformBounds : Prop := IsPolynomialRingsEqPred1216 fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : MatrixLinearNs1134 g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' absProdDef D.X θ 𝒰 ∧
    (U.x = fun v => cardProdDef θ c₀ 𝒰 (pt v)) ∧ CoreArithmeticNs82 U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, IsMvpolyPolyPrimeEqPred U P) ∧
    ∀ v ∈ U.Ω, ∃ f : complexAnalyticDef_106 g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def IsMatrixLinearEqPred1360 : Prop := AnalyticConvexAbsStruct → MvpolyPolyIdealStruct112 → ArtinGaloisStruct8 → UniformBounds
def IsMatrixLinearEqPred1630 : Prop := ∀ (g : CoreArithmeticNs1034) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) P (f : complexAnalyticDef_106 g → m), IsMvpolyPolyPrimeEqPred U P →
  ∀ j, ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def IsMatrixLinearEqPred1950 : Prop := IsMvpolyPolyIdealExistsPred170 → IsPolyDiffExistsPred → IsMatrixLinearEqPred1630
def IsConvexMeasureExistsPred152 : Prop := IsPolynomialRingsEqPred1216 fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯 (U : MatrixLinearNs1134 g (Option κ)) P c₀
  (f : complexAnalyticDef_106 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → IsMvpolyPolyPrimeEqPred U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : ComplexAnalyticNs122 U v1, C.f = fun p => some (f p)
def IsMatrixLinearEqPred940 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → MatrixLinearNs996 → N.PolynomialRingsMapsNs → N.IsArtinGaloisExistsPred448 → CombinatoricsGraphNs1064.IsDetEventuallyPred → ArtinGaloisStruct8 → IsMatrixDetDerivEqPred → IsMatrixLinearEqPred1630 → IsConvexMeasureExistsPred152
def IsMatrixLinearEqPred1688 : Prop := IsDiffExistsPred10 → MatrixLinearNs1506 → IsComplexAnalyticEqPred148 → IsComplexAnalyticEqPred184 → IsPolynomialRingsLePred174 → IsMatrixLinearNeZeroPred52 → IsMatrixLinearEqPred862 → IsMatrixLinearEventuallyPred6 → UniformBounds → IsConvexMeasureExistsPred152 → MatrixLinearNs1428
def IsMatrixLinearEqPred1120 : Prop := IsDiffExistsPred10 → ArtinGaloisStruct8 → MvpolyPolyIdealStruct112 → IsMvpolyPolyEqZeroPred20 → IsMvpolyPolyIdealExistsPred170 → IsMatrixLinearNeZeroPred52 → UniformBounds → WittSubspaceNs26
def IsMatrixLinearEqPred424 : Prop := F.CanonicalHeights → CombinatoricsGraphNs1064.MatrixLinearNs1270 → MvpolyPolyCoeffStruct26

end PureShimura.ComplexAnalyticNs6
