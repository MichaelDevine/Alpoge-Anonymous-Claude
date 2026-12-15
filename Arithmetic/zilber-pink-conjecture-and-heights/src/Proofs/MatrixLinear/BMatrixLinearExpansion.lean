import Proofs.CoreArithmetic.PureShimuraBoundsAbelianHeightsNs252
import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq
import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582
import Proofs.ComplexAnalytic.ZLinearRecurrenceNs138
import Proofs.MatrixLinear.UIdealIdeal
import Proofs.PolynomialRings.CoreArithmeticNs1418PolynomialRings1176
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixCardStruct6
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix PureShimura MvPolynomial
open MatrixLinearNs642 (CombinatoricsGraphNs30)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 Lie MatrixLinearNs1568 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 artin_galois_exists_of_submodule_lem TensorLiouvilleNs68 ConvexMeasureNs1122 CombinatoricsGraphNs10 ConvexMeasureCellNs8 ConvexMeasureNs1540 IsCoreArithmeticIffPred24)
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs232 IsMvpolyPolyAbsExistsPred30)
open CoreArithmeticNs1418.U (Sub OptimalWithin ConvexMeasureSitesNs IsNcardAbsLePred38)
open CoreArithmeticNs3740 (ConvexMeasureNs1758 CoreArithmeticNs1748 MatrixLinearNs2340)

section
variable {D : PolynomialRingsNs280} {g m : ℕ} (c : CombinatoricsGraphNs30 D.L D.y₀ g m) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g)
def MatrixLinearExpansionNs (D : PolynomialRingsNs280) (R : ℕ) : Prop := ContainsSpecialLinear R ∧ ConvexMeasurePermNs D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def SchemesCurvesNs922 : Prop := ∀ x ∈ D.X, c.ArtinGaloisNs2824 (τ x) x
def CoreArithmeticNs3426 (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.rho ℝ v ^ 2).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)
def WittSubspaceNs24 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (u : Fin D.n → IsPolynomialRingsEqPred490 D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => matrix_linear_prop_of_prime_lem_26 (u k))
def IsFinrankEqPred22 (γ : matrixLinearDef_768 D.n) (δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) : Prop := γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ x ∈ D.X, τ (arithmeticAction γ x) = MatrixLinearNs2372.arithmeticAction δ.1 (τ x)
def MatrixLinearNs596 (M : ℕ) (Λ : Subgroup (matrixLinearDef_768 D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ artin_galois_exists_of_submodule_lem g M, IsFinrankEqPred22 τ γ δ) ∧
  ∀ δ ∈ artin_galois_exists_of_submodule_lem g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = MatrixLinearNs2372.arithmeticAction δ.1 (τ x) → ∃ γ, IsFinrankEqPred22 τ γ δ
def card_iff_lem_18 (D : PolynomialRingsNs280) (f : MatrixLinearNs718 D.L D.y₀ → ℂ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {x ∈ D.X | ∀ B, IsFrame D.L D.y₀ x B → f B = 0}
def IsMatrixLinearExistsPred262 (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ absDef_314 g, ∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (MatrixLinearNs2372.arithmeticAction γ.1 σ)
def TensorLiouvilleUltraNs {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ ConvexMeasureNs1122 (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, ConvexMeasureNs1122 (θ x) (θ x') → x = x') → P.card ≤ Δ
def MatrixLinearNs2764 (M a : ℕ) (S V : Set (ArtinGaloisNs1088 g)) : Prop := MatrixLinearNs2372.Closed2 (MatrixLinearNs2372.artinGaloisDef_872 M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, PolynomialRingsNs232 Set.univ a Θ ∧ (∃ σ ∈ Y, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ) Θ = 0
def IsNcardAbsLePred30 (M ω : ℕ) (V : Set (ArtinGaloisNs1088 g)) : Prop := {W | OptimalWithin M V W}.Finite ∧ {W | OptimalWithin M V W}.ncard ≤ ω ∧
  ∀ W, OptimalWithin M V W → IsMvpolyPolyAbsExistsPred30 Set.univ M ω W
end
def IsSubmodulePropPred4 (P : ∀ (D : PolynomialRingsNs280) {g m : ℕ}, CombinatoricsGraphNs30 D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) g m (c : CombinatoricsGraphNs30 D.L D.y₀ g m) R, MatrixLinearExpansionNs D R → IsCoreArithmeticLePred402 c R → P D c R

def SumStruct4 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ContainsSpecialLinear R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, AbelianHeightsNs252 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, AbelianHeightsNs252 (E 1 R) (G i j)
def IsAbsMemPred40 : Prop := ∀ D R, MatrixLinearExpansionNs D R → ∃ y u, WittSubspaceNs24 D y u ∧ ∀ k i, AbelianHeightsNs252 (E 5 R) (u k i)
def IsMatrixLinearEqPred868 : Prop := SumStruct4 → IsAbsMemPred40
def IsMatrixLinearExistsPred190 : Prop := IsSubmodulePropPred4 fun D _ _ _ R => ∃ g m, ∃ (c : CombinatoricsGraphNs30 D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ IsCoreArithmeticLePred402 c (E 8 R) ∧ CoreArithmeticNs3426 c q
def IsMatrixLinearEqPred1098 : Prop := SumStruct4 → IsAbsMemPred40 → IsMatrixLinearExistsPred190
def IsMatrixLinearExistsPred622 : Prop := IsSubmodulePropPred4 fun D _ _ c R => ∀ q τ, 0 < q → CoreArithmeticNs3426 c q → SchemesCurvesNs922 c τ → ∃ B ≤ E 3 R, ConvexMeasureNs1758 D 1 c.ρ τ B q
def IsMatrixLinearEqPred720 : Prop := SumStruct4 → IsMatrixLinearExistsPred622
def MvpolyPolyStruct118 : Prop := IsSubmodulePropPred4 fun _ g _ c R => ∃ N ≤ E 16 R, MatrixLinearNs2372.SchemesCurvesNs30 (c.complexAnalyticDef_2 : Set (AbelianHeightsNs14 g ℚ)) N
def IsPolyCoeffNatDegNeZeroPred8 : Prop := IsSubmodulePropPred4 fun D g _ c R => IsMatrixLinearExistsPred262 g R → ∀ τ, SchemesCurvesNs922 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = MatrixLinearNs2372.arithmeticAction δ.1 (τ x) → ∃ γ, IsFinrankEqPred22 τ γ δ
def IsMatrixLinearEqPred512 : Prop := SumStruct4 → MvpolyPolyStruct118 → CoreArithmeticNs1418.IsAbelianHeightsLePred70 → IsPolyCoeffNatDegNeZeroPred8
def CardStruct106 : Prop := ∀ D g r τ (B q N R : ℕ) Λ, MatrixLinearExpansionNs D R → ConvexMeasureNs1758 (g := g) D 1 r τ B q → IsMatrixLinearExistsPred262 g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, IsMatrixLinearEqPred634 D.L D.y₀ γ) → (∀ γ δ, TensorLiouvilleNs68 N δ.1 1 → IsFinrankEqPred22 τ γ δ → γ ∈ Λ) → WittSubspaceNs16 D.L D.y₀ Λ (E 12 R)

def IsMatrixLinearExistsPred318 : Prop := ∀ D g r τ (B q : ℕ) y u, ConvexMeasureNs1758 (g := g) D 1 r τ B q → WittSubspaceNs24 D y u → ∃ 𝒥, CoreArithmeticNs1748 D 1 τ (2 * q) 1 𝒥
def IsCardMemPred4 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → MatrixLinearNs2340 g M (8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g M)).factorial) ∧
  ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 (2 * M ^ 2) δ.1 1 → δ ∈ artin_galois_exists_of_submodule_lem g M
def IsAbsIffPred12 : Prop := ∀ D : PolynomialRingsNs280, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ k Z, (∃ f, IsForm D.L D.y₀ Γ k f ∧ Z = card_iff_lem_18 D f) ↔
  ∃ f, D.ComplexAnalyticNs154 f ∧ AbelianHeightsNs16.CoreArithmeticNs1810 D Γ k f ∧ CombinatoricsGraphNs1064.AbelianHeightsNs314 D k f ∧ Z = {x ∈ D.X | f x = 0}
def IsMatrixLinearEqPred1128 (P : ∀ (D : PolynomialRingsNs280) {g m : ℕ}, CombinatoricsGraphNs30 D.L D.y₀ g m → (IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) → ℕ → Subgroup (matrixLinearDef_768 D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) g m (c : CombinatoricsGraphNs30 D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, SchemesCurvesNs922 c τ → ConvexMeasureCellNs8 g M 𝒯 → 3 ∣ M → MatrixLinearNs596 τ M Λ → 0 < p → 0 < b → Even b →
    MatrixLinearNs2340 g M b → CoreArithmeticNs1748 D 1 τ p 1 𝒥 → P D c τ M Λ p b
def IsAbsExistsPred218 : Prop := IsMatrixLinearEqPred1128 fun D g _ _ τ M Λ p b => ∀ ω W, IsMvpolyPolyAbsExistsPred30 Set.univ M ω W → CutOutInWeight D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def IsMatrixLinearEqPred216 : Prop := IsAbsIffPred12 → IsAbsExistsPred218
def IsMatrixLinearIffPred120 : Prop := IsMatrixLinearEqPred1128 fun D _ _ c τ M Λ _ b => ∀ k f, IsForm D.L D.y₀ Λ k f →
  ∃ u, CoreArithmeticNs192.NormStruct (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ card_iff_lem_18 D f
def IsMatrixLinearEqPred836 : Prop := IsAbsIffPred12 → IsMatrixLinearIffPred120

def MvpolyPolyIdealStruct148 : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, CoreArithmeticNs1418.CoreArithmeticNs3170 g M b₀ → CoreArithmeticNs1418.ContInjCardStruct g M b₁ → b₀ ≤ b → b₁ ≤ b →
  CoreArithmeticNs1418.MatrixLinearNs1524 g (1 / MatrixLinearNs2372.N.zmodZmodDef g) b → ConvexMeasureNs1540 𝔥 σ → MatrixLinearNs2372.SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → N ≤ b → TensorLiouvilleUltraNs (MatrixLinearNs2372.IsAbsExistsPred6 𝔥) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (E 2 b)
def IsMatrixLinearEqPred1434 : Prop := CoreArithmeticNs1418.NormStruct40 → ArtinGaloisNs1714.IsCardLePred72 → MvpolyPolyIdealStruct148
def ArtinGaloisStruct436 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  TensorLiouvilleUltraNs X θ Δ → let G := fun b (u : A → ℂ) => AbelianHeightsNs16.combinatoricsGraphDef_36 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def matrix_linear_eq_lem_1086 : Prop := Z.MvpolyPolyIdealStruct8 → ArtinGaloisStruct436
def IsMatrixLinearEqPred1830 : Prop := ∀ g M (𝔥 : Lie g) σ Δ, ConvexMeasureSitesNs g M → ConvexMeasureNs1540 𝔥 σ → TensorLiouvilleUltraNs (MatrixLinearNs2372.IsAbsExistsPred6 𝔥) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) Δ →
  let S := MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 𝔥)
  (∃ Z, IsMvpolyPolyAbsExistsPred30 Set.univ M Δ Z ∧ OptimalWithin M Z S) ∧ ∀ b u, CoreArithmeticNs192.NormStruct (MatrixLinearNs2372.IsAbsExistsPred6 𝔥) M b u →
    MatrixLinearNs2764 M (Δ * b) S (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) {σ ∈ MatrixLinearNs2372.IsAbsExistsPred6 𝔥 | u σ = 0})
def IsMatrixLinearEqPred1884 : Prop := ArtinGaloisStruct436 → IsMatrixLinearEqPred1830
def IsFinrankNcardAbsLePred : Prop := ∀ g M, 0 < M → CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ConvexMeasureSitesNs g M ∧ CoreArithmeticNs1418.ContInjCardStruct g M (E 23 M) ∧
  ∀ δ (V : Set (ArtinGaloisNs1088 g)), IsMvpolyPolyAbsExistsPred30 Set.univ M δ V → IsNcardAbsLePred30 M (ack 8 (δ + M + 3)) V
def ArtinGaloisNs3128 : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (ArtinGaloisNs1088 g)), ConvexMeasureSitesNs g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (ArtinGaloisNs1088 g)), IsMvpolyPolyAbsExistsPred30 Set.univ M δ V → IsNcardAbsLePred30 M (C δ) V) → Sub M S → IsMvpolyPolyAbsExistsPred30 Set.univ M a S → V ⊆ S → MatrixLinearNs2764 M a S V →
    IsNcardAbsLePred30 M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def PolynomialRingsStruct412 : Prop := ∀ (D : PolynomialRingsNs280) g m (c : CombinatoricsGraphNs30 D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), SchemesCurvesNs922 c τ → ConvexMeasureSitesNs g M → MatrixLinearNs596 τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, IsMvpolyPolyAbsExistsPred30 Set.univ M ω W → CutOutInWeight D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, IsForm D.L D.y₀ Λ k f → MatrixLinearNs2764 M (a k) (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2)) (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (τ '' card_iff_lem_18 D f))) →
  (∀ δ, ∀ V ⊆ MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2), MatrixLinearNs2764 M (a δ) (MatrixLinearNs2372.abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (MatrixLinearNs2372.IsAbsExistsPred6 c.complexAnalyticDef_2)) V → IsNcardAbsLePred30 M (F δ) V) →
    OptimalBound D.L D.y₀ Λ fun δ => w (F δ)
def CombinatoricsGraphNs734 : Prop := ∀ (D : PolynomialRingsNs280) Γ, SchemesCurvesGaloisNs D.L D.y₀ Γ → MatrixLinearNs2372.F.ArtinGaloisStruct628 D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) ∧ WellDefined D.L D.y₀ Γ
def IsMatrixLinearLePred98 : Prop := ∀ (D : PolynomialRingsNs280) (Γ₀ Λ : Subgroup (matrixLinearDef_768 D.n)) i δ V, WittSubspaceNs16 D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → CutOutInWeight D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, CutOutInWeight D.L D.y₀ Γ₀ δ (arithmeticAction γ '' V)) ∧ CutOutInWeight D.L D.y₀ Λ (i ^ 2 * δ) (abelian_heights_le_lem_94 Λ V)
def IsMatrixLinearLtPred70 : Prop := ∀ (D : PolynomialRingsNs280) Λ Γ R (C : ℕ → ℕ), ContainsSpecialLinear R → WittSubspaceNs16 D.L D.y₀ Λ R → WittSubspaceNs16 D.L D.y₀ Γ R → Monotone C →
  OptimalBound D.L D.y₀ Λ C → OptimalBound D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def IsComplexAnalyticEqPred146 : Prop := CombinatoricsGraphNs734 → IsMatrixLinearLePred98 → IsMatrixLinearLtPred70
def IsMatrixLinearEqPred862 : Prop := IsAbsMemPred40 → IsMatrixLinearExistsPred190 → IsMatrixLinearExistsPred622 → MvpolyPolyStruct118 → IsPolyCoeffNatDegNeZeroPred8 → CardStruct106 → IsMatrixLinearExistsPred318 → IsCardMemPred4 → IsAbsExistsPred218 → IsMatrixLinearIffPred120 → MvpolyPolyIdealStruct148 → IsMatrixLinearEqPred1830 → IsFinrankNcardAbsLePred → ArtinGaloisNs3128 → PolynomialRingsStruct412 → IsMatrixLinearLtPred70 →
  CoreArithmeticNs1418.IsAbelianHeightsLtPred4 → CoreArithmeticNs1418.IsAbelianHeightsLePred70 → IsAbsExistsPred178

end PureShimuraBounds.B
