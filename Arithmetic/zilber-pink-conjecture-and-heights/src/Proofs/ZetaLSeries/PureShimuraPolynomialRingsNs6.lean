import Proofs.MatrixLinear.PureShimuraPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
open PolynomialRingsNs280

namespace PolynomialRingsNs280
variable (D : PolynomialRingsNs280)
def PolynomialRingsNs6 (P : matrixLinearDef_768 D.n) (c : ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, MatrixLinearNs2372.ConvexMeasureNs1494 c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.exp_norm_exists_lem_6 y * P.1.map (Int.cast : ℤ → ℝ)) χ
def matrixLinearDef_428 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef (D.submoduleDef_14 y) y)
def IsMatrixLinearExistsPred94 (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.ConvexMeasureNs1540 U y ∧ D.SchemesCurvesNs30 U N ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)
def CoreArithmeticNs2664 (y : IsPolynomialRingsEqPred490 D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.ConvexMeasureNs1540 U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.submoduleDef_14 y) ∧ D.SchemesCurvesNs30 U N
abbrev PolynomialRingsNs272 := WittSubspaceNs904 D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 3)
variable {D} (C : D.LinearRecurrenceNs6)
def LinearRecurrenceNs6.ArtinGaloisNs846 (k : IntermediateField ℚ ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def LinearRecurrenceNs6.PolynomialRingsNs56 (k : IntermediateField ℚ ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end PolynomialRingsNs280
def IsZetaLseriesLtPred2 (P : ∀ (D : PolynomialRingsNs280) (_ : ℕ) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def IsArtinGaloisExistsPred504 : Prop := ∀ D : PolynomialRingsNs280, ∃ (c : ℝ) (PP : Finset (matrixLinearDef_768 D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ P ∈ PP, D.PolynomialRingsNs6 P c (arithmeticAction γ y)
def IsMvpolyPolyDerivExistsPred10 : Prop := ∀ (D : PolynomialRingsNs280) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧ ∀ y, D.PolynomialRingsNs6 P c y → ∃ a ∈ 𝒞, y ∈ a.set
def IsAbsExistsPred70 : Prop := ∀ (D : PolynomialRingsNs280) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.PolynomialRingsNs6 P c y → D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U N →
  ∃ v : CoreArithmeticNs1920 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, submoduleDef_248 (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 (v *ᵥ a)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0
def IsConvexMeasureEqPred2 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def MvpolyPolyCoeffStruct26 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ W, MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W ↔
  MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) W = W
def MatrixLinearNs1428 : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ y c₀, D.ArtinGaloisNs2220 y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.ArtinGaloisNs1668 U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.submoduleAbsDef U (y 0)) ∧ ∀ a b,
    IsMvpolyPolyMatrixExistsPred142 a (fun t => D.co D.y₀ (y t)) → IsMvpolyPolyMatrixExistsPred142 b (fun t => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (y t)) → D.finrankDef_12 U (y 0) + 1 ≤ a + b
def WittSubspaceNs26 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ W, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W →
  ∃ (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (U : MatrixLinearNs1520 D.n), B ⊆ W ∧ h ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) B) ∧
    (∀ f f', D.ComplexAnalyticNs154 f → D.ComplexAnalyticNs154 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.CoreArithmeticNs236 U y ∧ B ⊆ D.submoduleAbsDef U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → matrixLinearDef_768 D.n),
      (∀ i, γ i ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ ∀ y ∈ B, arithmeticAction (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def MvpolyPolyIdealStruct166 : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ (a : D.MatrixLinearNs1498) V (ε : ℝ), MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (v : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ),
      D.ArtinGaloisNs2220 y ∧ MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.WittSubspacePointsNs4 (w t) (y t)
def ArtinGaloisStruct436 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ U y, D.ArtinGaloisNs1668 U y →
  MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) ∧
    MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) = D.finrankDef_12 U y
def IsFinrankExistsPred106 : Prop := ∀ (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) σ y y' u, (S.C D).SchemesCurvesNs244 σ y y' u → D.sd y' = D.sd y ∧
  CombinatoricsGraphNs26 u (D.submoduleDef_14 y) (D.submoduleDef_14 y') ∧ ∀ U, D.CoreArithmeticNs236 U y → ∃ U', D.CoreArithmeticNs236 U' y' ∧ CombinatoricsGraphNs26 u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.finrankDef_12 U' y' = D.finrankDef_12 U y ∧
    ∀ x ∈ D.submoduleAbsDef U y, ∃ x' ∈ D.submoduleAbsDef U' y', ∃ v, (S.C D).SchemesCurvesNs244 σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      arithmeticAction γ '' D.submoduleAbsDef U' y' = D.submoduleAbsDef U' y' ∧ MatrixLinearNs774 N (v N) (γ.1 * u N)
def IsZetaLseriesExistsPred2 : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) σ α y y' y'' u u'', D.Hom D' α → C.SchemesCurvesNs244 σ y y' u →
  C'.SchemesCurvesNs244 σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ CoreArithmeticNs2200 u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : PolynomialRingsNs280) {g : ℕ} (U : MatrixLinearNs1520 D.n) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) : Prop :=
  D.CoreArithmeticNs236 U y ∧ τ ∈ MatrixLinearNs2372.absDef_314 g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, MatrixLinearNs2372.PolynomialRingsNs660 (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] MatrixLinearNs2372.AbelianHeightsNs14 g ℝ, (∀ x, r (matrix_linear_prop_of_prime_lem_26 x) = MatrixLinearNs2372.toR (ρ x)) ∧
      ∀ x ∈ matrixLinearDef_666 U, MatrixLinearNs2372.artinGaloisDef_132 τ * r x - r x * MatrixLinearNs2372.artinGaloisDef_132 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def IsZetaLseriesExistsPred : Prop := ∀ (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (g : ℕ) U ρ σ y y' u (τ τ' : MatrixLinearNs2372.ArtinGaloisNs1088 g) v, Real D U ρ y τ →
  (S.C D).SchemesCurvesNs244 σ y y' u → MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' v → MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ CombinatoricsGraphNs26 u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ), submoduleDef_248 a ∈ U → submoduleDef_248 b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → MatrixLinearNs2372.combinatoricsGraphDef_32 A = (d : ℚ) • ρ (submoduleDef_248 a) → MatrixLinearNs2372.combinatoricsGraphDef_32 B = (d : ℚ) • ρ' (submoduleDef_248 b) →
        MatrixLinearNs2372.TensorLiouvilleNs68 N (v N * A) (B * v N)
def IsMatrixLinearEqPred1402 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y u, C.SchemesCurvesNs244 σ y y u → ∀ a, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def InjStruct50 : Prop := ∀ (S : WittSubspaceNs1120) (D : PolynomialRingsNs280), MatrixLinearNs2372.F.Spec D.X ((S.C D).θ 3) D.PolynomialRingsNs272 D.matrixLinearDef_428 D.IsMatrixLinearExistsPred94 ((S.C D).ζ 3)
def IsAbsExistsPred366 : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  MatrixLinearNs2372.F.AbelianHeightsNs6 D.X θ D.matrixLinearDef_428 D.IsMatrixLinearExistsPred94
def PolynomialRingsNs58 : Prop := (∀ D : PolynomialRingsNs280, ∃ (r : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  MatrixLinearNs2372.F.IsAbsEqPred30 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) D.PolynomialRingsNs272) → ZilberPink
def IsPolynomialRingsEqPred (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  ∃ N, D.CoreArithmeticNs2664 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def ComplexAnalyticNs108 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k N, (S.C D).ArtinGaloisNs846 k y → D.CoreArithmeticNs2664 y N →
  (S.C D).PolynomialRingsNs56 k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : MatrixLinearNs1520 D.n) (X : ℕ), U ≠ ⊥ ∧
    D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ D.SchemesCurvesNs30 U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def IsPolynomialRingsEqPred1576 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y k U X, (S.C D).ArtinGaloisNs846 k y → D.CoreArithmeticNs236 U y → U ≤ D.submoduleDef_14 y → U ≠ ⊥ →
  D.SchemesCurvesNs30 U X → ∃ y₁ k₁, (S.C D).ArtinGaloisNs846 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.submoduleDef_14 y₁) < Module.finrank ℚ (D.submoduleDef_14 y) ∧ ∀ N₁, D.CoreArithmeticNs2664 y₁ N₁ → ∃ N, D.CoreArithmeticNs2664 y N ∧ N ≤ (X + N₁ + 2) ^ c
def IsArtinGaloisEqPred1432 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, MatrixLinearNs2372.F.IsArtinGaloisExistsPred264 D.X ((S.C D).θ 3) D.matrixLinearDef_428 D.IsMatrixLinearExistsPred94 ⊥
def IsZetaLseriesEqPred : Prop := ∀ S, IsPolynomialRingsEqPred S → ComplexAnalyticNs108 S → IsPolynomialRingsEqPred1576 S → IsArtinGaloisEqPred1432 S
def IsDedekindZetaDiffOnDiffExistsPred : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : WittSubspaceNs1120 → Prop) (t : MatrixLinearNs2372.F.ArtinGaloisStruct82) (sys : ∃ S, W S) (spec : InjStruct50) (abelian_heights_le_lem_94 : IsAbsExistsPred366) (st : PolynomialRingsNs58)
    (norm_le_lem_740 : ∀ S, W S → IsPolynomialRingsEqPred S) (ht : ∀ S, W S → IsPolynomialRingsEqPred S → ComplexAnalyticNs108 S) (lt : ∀ S, IsPolynomialRingsEqPred1576 S) (artinGaloisDef_132 : IsZetaLseriesEqPred) : ZilberPink := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (artinGaloisDef_132 S (norm_le_lem_740 S w) (ht S w (norm_le_lem_740 S w)) (lt S) D) (abelian_heights_le_lem_94 D _ _ _ b)⟩

end PureShimura
