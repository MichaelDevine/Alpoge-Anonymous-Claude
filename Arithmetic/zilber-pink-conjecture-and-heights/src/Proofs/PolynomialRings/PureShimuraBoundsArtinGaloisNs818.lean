import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.ArtinGalois.PureShimuraBoundsAbs436
import Proofs.ArtinGalois.TopCoreArithmeticNs2402
import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.ArtinGalois.ATensorLiouville6

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open ArtinGaloisNs298 (ArtinGaloisNs3186)

def ArtinGaloisNs818 (D : PolynomialRingsNs280) (R : ℕ) : Prop := ContainsSpecialLinear R ∧ ConvexMeasurePermNs D.L R ∧ IsArtinGaloisEqPred1018 ℝ R D.y₀
def MatrixLinearNs1734 {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, PolynomialRingsNs410 R (α i j)
def MatrixLinearNs1282 {n : ℕ} (R : ℕ) (γ : matrixLinearDef_768 n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def ConvexMeasureSitesNs (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure MatrixLinearNs898 (D D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : IsPolynomialRingsEqPred490 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  cen : ad D'.L ℝ z * submoduleMatrixMatrixDef_2 α = 0 ∧ D'.deriv_sum_eq_of_coeff_lem (D'.submoduleDef_14 z) = ⊥
  mem : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ D'.X
def IsPolynomialRingsExistsPred280 {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
structure MatrixLinearNs1586 (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, MatrixLinearNs826.ComplexAnalyticNs18 M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : PolynomialRingsNs410 b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def PolynomialRingsNs2324 (c : ℕ) : Prop := ∀ y k η, C.ArtinGaloisNs846 k y → C.PolynomialRingsNs56 k y η → ∃ N, D.CoreArithmeticNs2664 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def PolynomialRingsNs1464 (c : ℕ) : Prop := ∀ y k N, C.ArtinGaloisNs846 k y → D.CoreArithmeticNs2664 y N →
  C.PolynomialRingsNs56 k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : MatrixLinearNs1520 D.n) (X : ℕ), U ≠ ⊥ ∧
    D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ D.SchemesCurvesNs30 U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def MatrixLinearNs514 (c : ℕ) : Prop := ∀ y k U X, C.ArtinGaloisNs846 k y → D.CoreArithmeticNs236 U y → U ≤ D.submoduleDef_14 y → U ≠ ⊥ →
  D.SchemesCurvesNs30 U X → ∃ y₁ k₁, C.ArtinGaloisNs846 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.submoduleDef_14 y₁) < Module.finrank ℚ (D.submoduleDef_14 y) ∧ ∀ N₁, D.CoreArithmeticNs2664 y₁ N₁ → ∃ N, D.CoreArithmeticNs2664 y N ∧ N ≤ (X + N₁ + 2) ^ c
def IsArtinGaloisExistsPred138 (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.IsMatrixLinearExistsPred94 (D.matrixLinearDef_428 p) N
variable (D)
def ConvexMeasureNs1340 (b : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ P, MatrixLinearNs1282 b P ∧ D.PolynomialRingsNs6 P (1 / b) y
def IsArtinGaloisExistsPred506 (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ConvexMeasureNs1340 D b (arithmeticAction γ y)
def IsAbsExistsPred132 (M b : ℕ) : Prop := D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Subgroup.closure {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M | MatrixLinearNs1282 b γ} ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∃ t, MatrixLinearNs1282 b t ∧ t ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧ t⁻¹ * γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M
def MatrixLinearNs1524 (a b : ℕ) : Prop := ∀ U y N v, ConvexMeasureNs1340 D a y → D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def IsCardAbsExistsPred4 {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (𝔉 : IsPolynomialRingsEqPred490 D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  PolynomialRingsNs2300 D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (v : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ),
      D.ArtinGaloisNs2220 y ∧ MatrixLinearNs2372.ComplexAnalyticNs154 (MatrixLinearNs2372.artinGaloisDef_934 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 1 (MatrixLinearNs2372.artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.WittSubspacePointsNs4 (w t) (y t)
def MatrixLinearNs2450 {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, 𝔉 (arithmeticAction γ y)) ∧
  (∀ U y N v, 𝔉 y → D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ IsCardAbsExistsPred4 D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
structure ExplicitInequalities : Prop where
  nm : ∀ D M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → MatrixLinearNs1586 (S.C D) M (F R)
  matrixLinearDef_1292 : ∀ D D' α z M M' R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → ConvexMeasureSitesNs M R → ConvexMeasureSitesNs M' R → MatrixLinearNs1734 R α → IsArtinGaloisEqPred1018 ℝ R z → MatrixLinearNs898 D D' α z →
    IsArtinGaloisEqPred1512 (F R) (IsPolynomialRingsExistsPred280 D.X ((S.C D).θ M) fun y => (S.C D').θ M' (submoduleMatrixMatrixDef_2 α *ᵥ y + z))
def IsMatrixLinearExistsPred516 : Prop := ∃ S, ExplicitInequalities F S
def IsPolynomialRingsExistsPred146 : Prop := ∀ n (L : MatrixMatrixSumStruct n) R, ContainsSpecialLinear R → ConvexMeasurePermNs L R → ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, IsArtinGaloisEqPred1018 ℝ (F R) J'
def IsArtinGaloisExistsPred504 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsArtinGaloisExistsPred506 D (F R) ∧ MatrixLinearNs1524 D R (F R) ∧ ∀ M, 0 < M → M ≤ R → IsAbsExistsPred132 D M (F R)
def IsPolynomialRingsEqPred : Prop := ∀ D R, ArtinGaloisNs818 D R → PolynomialRingsNs2324 (S.C D) (F R)
def ComplexAnalyticNs108 : Prop := ∀ D R, ArtinGaloisNs818 D R → PolynomialRingsNs1464 (S.C D) (F R)
def IsPolynomialRingsEqPred1576 : Prop := ∀ D R, ArtinGaloisNs818 D R → MatrixLinearNs514 (S.C D) (F R)
def IsArtinGaloisEqPred1432 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b, ContainsSpecialLinear b → D.n ≤ b → PolynomialRingsNs410 b (C.ζ 3) → PolynomialRingsNs2324 C b → PolynomialRingsNs1464 C b → MatrixLinearNs514 C b → IsArtinGaloisExistsPred138 C (A 1 b)
def deriv_dvd_lem (n b δ e : ℕ) : ℕ := absDef_436 (n ^ 2 + 60) (δ + e + b)
def TensorLiouvilleNs22 : Prop := ∀ D R, ArtinGaloisNs818 D R → MatrixLinearNs2450 D ((S.C D).θ 3) (F R) (deriv_dvd_lem D.n (F R))
def IsCardLePred72 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∃ b, MatrixLinearNs2450 D (C.θ 3) b (deriv_dvd_lem D.n b)
def IsMonoExistsPred10 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∃ b c, (∀ e, Monotone (c · e)) ∧ MatrixLinearNs2450 D (C.θ 3) b c

def IsMvpolyPolyNcardExistsPred8 (D : PolynomialRingsNs280) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop :=
  {W | MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) D.PolynomialRingsNs272 V W}.Finite ∧ ({W | MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) D.PolynomialRingsNs272 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) D.PolynomialRingsNs272 V W → ∀ c : Fin (MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ PolynomialRingsNs232 K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def IsAbsExistsPred94 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b c, ContainsSpecialLinear b → D.n ≤ b → C.r 3 ≤ b → PolynomialRingsNs410 b (C.ζ 3) → IsArtinGaloisExistsPred138 C b → MatrixLinearNs2450 D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → FinitelyGeneratedOfDegree d K → PolynomialRingsNs2300 D.X (C.θ 3) K δ V →
    IsMvpolyPolyNcardExistsPred8 D (C.θ 3) K ((absDef_436 3 b * (c (δ + 1) (absDef_436 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, MatrixLinearNs2372.F.Optimal D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ 3)) D.PolynomialRingsNs272 V W → ∃ U y, D.ConvexMeasureNs1540 U y ∧ IsLeast {S | D.PolynomialRingsNs272 S ∧ W ⊆ S} (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)) ∧
      MatrixLinearNs806.MatrixLinearNs1724 U ((absDef_436 3 b * (c (δ + 1) (absDef_436 2 b) + 1) * d) ^ absDef_436 2 b)
structure CoreArithmeticNs1482 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (M b : ℕ) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear b ∧ D.n ≤ b ∧ ConvexMeasureSitesNs M b
  nm : MatrixLinearNs1586 C 3 b ∧ MatrixLinearNs1586 C M b
  matrixLinearDef_1292 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, IsArtinGaloisEqPred1512 b (IsPolynomialRingsExistsPred280 D.X (C.θ M) fun y => C.θ M (arithmeticAction γ y)) ∧ IsArtinGaloisEqPred1512 b (IsPolynomialRingsExistsPred280 D.X (C.θ M) (C.θ 3))
  gen : IsAbsExistsPred132 D M b
  artinGaloisDef_132 : IsArtinGaloisExistsPred138 C b
def IsMonoExistsPred8 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M b c, CoreArithmeticNs1482 C M b → (∀ e, Monotone (c · e)) → MatrixLinearNs2450 D (C.θ 3) b c → ∀ J ∈ matrix_linear_nonempty_lem_12 D.L, D.y₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J →
  ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 D.L J → ℂ), ∃ ζ, ArtinGaloisNs80 D.L J θ M (A 30 b) ζ ∧
    ConvexMeasureNs48 D.L J θ M ζ (fun δ e => absDef_436 9 (c (absDef_436 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def IsPolynomialRingsExistsPred284 : Prop := ∀ (D : PolynomialRingsNs280) M, 0 < M → 3 ∣ M → ∃ (C : D.LinearRecurrenceNs6) (b : ℕ), CoreArithmeticNs1482 C M b
def IsPolynomialRingsEqPred964 : Prop := IsPolynomialRingsExistsPred284 → IsMonoExistsPred8 → (IsMonoExistsPred10 → Uniform2) ∧ (IsCardLePred72 → ExplicitConstantsForm)
structure ConvexMeasureSitesNs2 : Prop where
  matrixLinearDef_1292 : PolynomialRingsNs712 F ∧ ∀ R, ContainsSpecialLinear R → F R ≤ ack 10 R
  nm : ExplicitInequalities F S
  sumDef_200 : IsPolynomialRingsExistsPred146 F
  red : IsArtinGaloisExistsPred504 F
  ar : IsPolynomialRingsEqPred F S ∧ ComplexAnalyticNs108 F S ∧ IsPolynomialRingsEqPred1576 F S
  card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22 F S
def IsMatrixLinearEqPred862 : Prop := IsArtinGaloisEqPred1432 → IsMonoExistsPred8 → ∀ F S, ConvexMeasureSitesNs2 F S → PolynomialRingsNs966

end PureShimuraBounds
