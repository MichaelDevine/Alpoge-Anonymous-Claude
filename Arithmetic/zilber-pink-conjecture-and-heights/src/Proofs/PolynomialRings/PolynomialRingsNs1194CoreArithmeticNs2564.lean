import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.ComplexAnalytic.PolynomialRingsNs736ComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PolynomialRingsNs120 Filter

def CoreArithmeticNs2564 {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, PolynomialRingsNs1074 ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def polynomialRingsDef_892 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {r : ℕ} (θ : IsPolynomialRingsEqPred490 D.n ℝ → V r) (k : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  MatrixLinearNs806.deriv_dvd_lem c (fun i x => θ x (J i)) y ^ k
def CoreArithmeticNs2922 (D : PolynomialRingsNs280) (e Ψ : CoreArithmeticNs1920 D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.artinGaloisDef_152 D.y₀ = 0 ∧
  Ψ * ((matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) = 1
structure ArtinGaloisNs846 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (K : MatrixLinearNs826.CoreArithmeticNs812 D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : ContainsSpecialLinear b ∧ ConvexMeasurePermNs D.L b ∧ ConvexMeasureSitesNs M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ IsPolynomialRingsEqPred380 D K b
  wr : ∃ k ≤ b, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ PolynomialRingsNs1074 ζ b (Q J) ∧ ∀ y ∈ D.X, polynomialRingsDef_892 K.toComplexAnalyticNs30 (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : PolynomialRingsNs736.IsNormLePred50 b C ∧ PolynomialRingsNs736.IsExpNormExistsPred8 b C
  co : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ t, MatrixLinearNs1282 b t ∧ t⁻¹ * γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M
  matrixLinearDef_1292 : CoreArithmeticNs2564 ζ b {p | ∃ u u', IsPolynomialRingsExistsPred280 D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def AbsStruct106 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, matrixLinearDef_38 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * matrixLinearDef_38 D y (D.pm y *ᵥ e)
def IsComplexAnalyticExistsPred62 : Prop := ∀ D, ∃ e Ψ, CoreArithmeticNs2922 D e Ψ
def IsPolynomialRingsLePred46 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) K M s (ζ : V s) b b', ArtinGaloisNs846 C K M ζ b → A 3 b ≤ b' → ArtinGaloisNs142 D M (C.θ M) ζ b'
def IsMvpolyPolyExistsPred136 : Prop := ∀ R, ContainsSpecialLinear R → ∃ (ζ : ℂ) (N : ℕ), PolynomialRingsNs410 (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), PolynomialRingsNs8 R P → PolynomialRingsNs1074 ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), IsArtinGaloisEqPred1512 R (· ∈ S) → CoreArithmeticNs2564 ![ζ] (A 3 R) S
def IsMvpolyPolyNormLePred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), ContainsSpecialLinear R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → IsArtinGaloisEqPred1018 ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → PolynomialRingsNs736.IsDetDerivNormExistsPred R b C → PolynomialRingsNs736.IsExpNormLePred2 b C →
  (∀ J, PolynomialRingsNs8 b (Q J) ∧ polynomialRingsDef_892 c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def IsPolynomialRingsExistsPred288 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M, 0 < M → 3 ∣ M → ∃ K s ζ b, ArtinGaloisNs846 C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsConvexMeasureNeZeroPred (P : ∀ D : PolynomialRingsNs280, D.LinearRecurrenceNs6 → ℕ → ℕ → Prop) : Prop := ∀ D M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → P D (S.C D) M R
def IsPolynomialRingsEqPred1030 : Prop := ∀ D R, ArtinGaloisNs818 D R → PolynomialRingsNs1402.CoreArithmeticNs842 F D R ∧ PolynomialRingsNs1402.ConvexMeasureNs74 F D (PolynomialRingsNs1402.SchemesCurvesStruct258 D) R
def IsFinrankLogAbsExistsPred : Prop := IsConvexMeasureNeZeroPred S fun D C M R => PolynomialRingsNs1402.Val F D R (C.θ M)
def IsPolynomialRingsLePred28 : Prop := IsConvexMeasureNeZeroPred S fun D C M R => ∀ (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D), ∀ k ≤ R, MatrixLinearNs826.ComplexAnalyticNs18 M k (C.θ M) →
  PolynomialRingsNs1402.CoreArithmeticNs1462 D (PolynomialRingsNs410 (F R)) (k * (c.N + 1) + 1) (C.θ M) (polynomialRingsDef_892 c (C.θ M) k)
def IsCoprimeMemPred4 : Prop := IsConvexMeasureNeZeroPred S fun _ C M R => ∃ K ζ, PolynomialRingsNs410 (F R) ζ ∧ ∃ b ≤ F R, ArtinGaloisNs846 C K M ![ζ] b
def core_arithmetic_eq_lem_23200 : Prop := PolynomialRingsNs712 F → ExplicitInequalities F S → IsFinrankLogAbsExistsPred (IsCombinatoricsGraphLePred60 F) S
def IsPolynomialRingsEqPred1306 : Prop := PolynomialRingsNs712 F → ExplicitInequalities F S → PolynomialRingsNs1402.IsMatrixDetDerivEqPred F → IsPolynomialRingsEqPred1030 F → IsFinrankLogAbsExistsPred F S → IsPolynomialRingsLePred28 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) S
def IsPolynomialRingsEqPred1378 : Prop := AbsStruct106 → IsComplexAnalyticExistsPred62 → PolynomialRingsNs712 F → PolynomialRingsNs736.complexAnalyticDef_104 F → PolynomialRingsNs736.IsDiffExistsPred10 F → IsMvpolyPolyIdealExistsPred54 (IsCombinatoricsGraphLePred60 F)
def IsMatrixLinearEqPred1718 : Prop := IsMvpolyPolyExistsPred136 → IsMvpolyPolyNormLePred → PolynomialRingsNs712 F → ExplicitInequalities F S → IsPolynomialRingsLePred28 F S → IsMvpolyPolyIdealExistsPred54 F → IsArtinGaloisExistsPred504 F → PolynomialRingsNs736.IsDetNormEqPred F S → PolynomialRingsNs736.IsExpNormAbsExistsPred2 F S → PolynomialRingsNs736.MvpolyPolyMatrixStruct36 F S → PolynomialRingsNs736.IsFinrankExistsPred28 F S → IsCoprimeMemPred4 (IsCombinatoricsGraphLePred60 F) S
def IsPolynomialRingsEqPred1330 : Prop := PolynomialRingsNs120.IsMatrixLinearEqPred862 → IsComplexAnalyticLePred → IsPolynomialRingsLePred46 → ArtinGaloisStruct594 F → (∀ D, ArtinGaloisNs452 (S.C D)) → IsMvpolyPolyIdealExistsPred54 F → IsCoprimeMemPred4 F S → IsArtinGaloisExistsPred504 F → IsPolynomialRingsExistsPred314 (IsCombinatoricsGraphLePred60 F)
def IsComplexAnalyticEqPred220 : Prop := PolynomialRingsNs120.IsMatrixLinearEqPred862 → IsComplexAnalyticExistsPred18 → IsPolynomialRingsLePred46 → IsAbsExistsPred346 → IsPolynomialRingsExistsPred288 → PureShimuraBounds.F.IsArtinGaloisExistsPred570 → PureShimura.IsAbsExistsPred70 → IsArtinGaloisExistsPred76

end PureShimuraBounds.PolynomialRingsNs1194
