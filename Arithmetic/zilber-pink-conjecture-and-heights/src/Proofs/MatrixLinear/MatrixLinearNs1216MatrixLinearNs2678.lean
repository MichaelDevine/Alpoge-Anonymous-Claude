import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.PolynomialRings.ComplexAnalyticNs108DiffOnDiff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
variable {g : CoreArithmeticNs1034} {D : PolynomialRingsNs280}
structure MatrixLinearNs2678 (g : CoreArithmeticNs1034) where
  c : ℂ
  R : ℝ
  β : ℂ → complexAnalyticDef_90 g
def MatrixLinearNs2678.IsAnalyticLtPred (a : MatrixLinearNs2678 g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def MatrixLinearNs2678.matrix_linear_eq_lem_120 (γ : IsMultiplicativeSpectrumPoint g) (a : MatrixLinearNs2678 g) : MatrixLinearNs2678 g := ⟨a.c, a.R, complexAnalyticDef_36 γ ∘ a.β⟩
def MatrixLinearNs42 (a b : MatrixLinearNs2678 g) : Prop := a.IsAnalyticLtPred ∧ b.IsAnalyticLtPred ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def IsMvpolyPolyExpExistsPred14 : Prop := ∃ C : ℕ, ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ) (ρ Y : ℝ), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → ConvexMeasureNs2124 h b o) → eval o Δ ≠ 0 →
  (polynomial_rings_eq_lem_776 h b o).Finite → (polynomial_rings_eq_lem_776 h b o).Nonempty → IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ → 1 ≤ Y → ((polynomial_rings_eq_lem_776 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsCardExistsPred20 Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : MatrixLinearNs2678 g) (k : ℕ), a.IsAnalyticLtPred ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | CoreArithmeticNs908 MatrixLinearNs42 k a (a.matrix_linear_eq_lem_120 γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', CoreArithmeticNs908 MatrixLinearNs42 k a a' ∧ a'.β a'.c = complexAnalyticDef_36 γ q.1
def IsMvpolyPolyExistsPred142 : Prop := ∀ (g : CoreArithmeticNs1034) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (WittSubspaceNs134 g (Option d) e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (X r : ℝ) (y : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsCardExistsPred20 X S Γ → (∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 r y u) h ≠ 0) →
  (∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 r y u, q) ∈ S → ∃ β, MatrixLinearNs118 S r y β ∧ β u = q) ∧
    ∀ β, MatrixLinearNs118 S r y β → (∀ β', MatrixLinearNs118 S r y β' → ∀ γ ∈ Γ, β' I = IsAbsEqPred26 γ (β I) → ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 T (β u)
def IsComplexAnalyticExistsPred14 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y ∈ D.X, (D.exp_norm_exists_lem_6 y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Eqv D κ (arithmeticAction γ y) (arithmeticAction γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y → AbelianHeightsNs314 (B ^ c) γ.1 ∧ AbelianHeightsNs314 (B ^ c) (γ⁻¹).1
def MatrixStruct100 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), CoreArithmeticNs1746 4 (T - 1) →
  (∀ n : ℕ, AbelianHeightsNs314 (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def IsAnalyticExistsPred10 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (T : D.core_arithmetic_eq_of_matrix_lem_476 3), Set.MapsTo β MatrixLinearNs4 D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) MatrixLinearNs4 → 0 < m → MatrixLinearNs774 4 T.1.1 1 → (∀ u ∈ MatrixLinearNs4, β (u + m) = arithmeticAction T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, MatrixLinearNs2860 D β b) ∧ (CombinatoricsGraphNs544 D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (arithmeticAction T.1 (β I)) ∧
    ∀ b, MatrixLinearNs2860 D β b → Eqv D ((m + 2) ^ c) (β I) b
def IsComplexAnalyticEqPred128 : Prop := F.CanonicalHeights → ComplexAnalyticNs6.IsDiffExistsPred10 → complexAnalyticDef_104 → IsComplexAnalyticExistsPred14 → MatrixStruct100 → IsAnalyticExistsPred10
def submoduleDef_244 {n : ℕ} (y : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n ℝ := y.map Int.cast
def submoduleDef_294 {n : ℕ} (Λ : Set (CoreArithmeticNs1920 n ℤ)) : Submodule ℝ (CoreArithmeticNs1920 n ℝ) := Submodule.span ℝ (submoduleDef_244 '' Λ)
def complexAnalyticDef_62 (a b : IsPolynomialRingsEqPred490 D.n ℝ) : Module.End ℝ (CoreArithmeticNs1920 D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (CoreArithmeticNs1920 n ℝ)) (Λ : Set (CoreArithmeticNs1920 n ℤ)) : Prop := ∀ y ∈ submoduleDef_294 Λ, φ y ∈ submoduleDef_294 Λ
section
variable {G : Type} [Group G]
def MatrixLinearNs92 (σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (Λ : Set (CoreArithmeticNs1920 D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure ConvexMeasureNs1988 (ρ : Bool → G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (𝒯 : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => arithmeticAction (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, MatrixLinearNs774 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, MatrixLinearNs92 (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (complexAnalyticDef_62 (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, arithmeticAction (ρ false γ).1 Z = Z) ∧ ∀ Λ, MatrixLinearNs92 (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (complexAnalyticDef_62 (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (v : CoreArithmeticNs1920 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  ∃ x, (∀ γ, complexAnalyticDef_62 (arithmeticAction (σ γ).1 x) (arithmeticAction (σ γ).1 x) (submoduleDef_244 v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def PolynomialRingsNs1658 (σ : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, AbelianHeightsNs314 B (σ a).1.1 ∧ AbelianHeightsNs314 B (σ a)⁻¹.1.1
end
def complexAnalyticDef_130 {d e : Type} (R : CoreArithmeticInjNs2 D g) (S : Set (WittSubspaceNs134 g d e)) : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def core_arithmetic_le_lem_14 (R : CoreArithmeticInjNs2 D g) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (j : Bool) : Γ →* D.core_arithmetic_eq_of_matrix_lem_476 3 := (R.ρ j).comp Γ.subtype
def IsMvpolyPolyMemPred : Prop := ∀ (D : PolynomialRingsNs280) (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e)) Γ,
  AnalyticMvpolyPolyStruct h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, MatrixLinearNs774 4 (R.ρ j γ).1.1 1) → ConvexMeasureNs1988 (core_arithmetic_le_lem_14 R Γ) (complexAnalyticDef_130 R S)
def IsComplexAnalyticEqPred22 : Prop := F.CanonicalHeights → F.MatrixLinearNs992 → F.PolynomialRingsNs1912 → F.PolynomialRingsNs2336 → F.ArtinGaloisNs674 → ComplexAnalyticNs6.IsDiffExistsPred10 → CombinatoricsGraphNs1064.IsAnalyticNormExistsPred2 → ComplexAnalyticNs6.PolynomialRingsNs954 → IsMvpolyPolyExistsPred290 → IsMvpolyPolyMemPred
def IsMatrixLinearExistsPred396 (P : ∀ (D : PolynomialRingsNs280) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.core_arithmetic_eq_of_matrix_lem_476 3) → Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, ConvexMeasureNs1988 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def IsPolynomialRingsIffPred : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → CoreArithmeticNs1920 n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → IsMatrixLinearExistsPred384 y → 2 ≤ B → (∀ k γ, ConvexMeasureNs104 A k γ → AbelianHeightsNs314 (B ^ (k + 1)) (y γ)) →
  ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ φ : CoreArithmeticNs1920 n ℤ →+ CoreArithmeticNs1920 n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ ArtinGaloisClosureNs K c fun γ => φ (y γ) = 0
def IsLinIndepExistsPred20 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (A : Set G) (y : CoreArithmeticNs1920 D.n ℤ) (B : ℝ), 2 ≤ B →
  AbelianHeightsNs314 B y → PolynomialRingsNs1658 σ A B → PolynomialRingsNs1658 σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, ConvexMeasureNs104 A k γ → AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (o γ) ∧ PolynomialRingsNs1658 σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, ConvexMeasureNs104 A c (w i)) ∧ LinearIndependent ℝ (fun i => submoduleDef_244 (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, submoduleDef_244 (o γ) ∈ submoduleDef_294 (Set.range (o ∘ w))
def MatrixStruct20 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ U y N v, D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → AbelianHeightsNs314 (N * B ^ c) v) ∧
  (∀ x, complexAnalyticDef_62 x x (submoduleDef_244 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 U) ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.MatrixLinearNs80 (U.map (submoduleDef_162 γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def IsLinIndepExistsPred6 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → CoreArithmeticNs1920 D.n ℤ) (B : ℝ), D.ArtinGaloisNs1668 U y → D.MatrixLinearNs80 U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, AbelianHeightsNs314 B (x i)) → LinearIndependent ℝ (fun i => submoduleDef_244 (x i)) → Stab (complexAnalyticDef_62 y y) (Set.range x) →
  (∀ z ∈ submoduleDef_294 (Set.range x), Commute z (submoduleDef_244 v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (matrix_linear_exists_lem_470 l (x i)) (matrix_linear_exists_lem_470 l v)) → l ∣ m
def ArtinGaloisNs992 : Prop := IsMatrixLinearExistsPred396 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.ArtinGaloisNs1668 U (s false) → D.MatrixLinearNs80 U N v → (N : ℝ) ≤ B → PolynomialRingsNs1658 (ρ false) A B →
  (PolynomialRingsNs1658 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, matrix_linear_exists_lem_470 l (ρ true γ * (ρ false γ)⁻¹).1.1 * matrix_linear_exists_lem_470 l v = v' * matrix_linear_exists_lem_470 l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, AbelianHeightsNs314 B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (matrix_linear_exists_lem_470 l (ρ false (γ * T * γ⁻¹)).1.1) (matrix_linear_exists_lem_470 l v)) → l ∣ m
def IsMatrixLinearEqPred574 : Prop := F.CanonicalHeights → IsComplexAnalyticExistsPred14 → MatrixStruct100 → IsLinIndepExistsPred20 → IsLinIndepExistsPred6 → ArtinGaloisNs992
def IsPolynomialRingsEqPred1350 : Prop := IsMatrixLinearExistsPred396 fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), IsComplexAnalyticMemPred8 D U (s false) → D.MatrixLinearNs80 U N v →
  Core (ρ false) v (s false) → IsComplexAnalyticMemPred8 D U' (τ false) → D.SchemesCurvesNs30 U' N' → (N' : ℝ) ≤ B → D.ArtinGaloisNs1668 U' (s false) → ConvexMeasurePermNs D (s false) (B ^ c)
def IsMatrixLinearEqPred136 : Prop := F.CanonicalHeights → F.MatrixLinearNs992 → F.MatrixLinearNs2856 → F.PolynomialRingsNs1912 → F.ArtinGaloisNs2432 → MatrixStruct20 → CardStruct106 → IsPolynomialRingsEqPred1350
def IsDiffExistsPred6 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ z : CoreArithmeticNs1920 D.n ℝ, ∃ F : Bool → CoreArithmeticNs1920 D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (complexAnalyticDef_62 y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (AbelianHeightsNs314 μ z → ∀ b, AbelianHeightsNs314 (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, AbelianHeightsNs314 μ (f b)) → AbelianHeightsNs314 (B ^ c * μ) (complexAnalyticDef_62 y y z))
def IsPolynomialRingsExistsPred428 : Prop := IsMatrixLinearExistsPred396 fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, PolynomialRingsNs1658 (ρ false) A B → AbelianHeightsNs314 B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  complexAnalyticDef_62 (τ false) (τ false) (submoduleDef_244 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, ConvexMeasureNs104 A c γ →
    AbelianHeightsNs314 η (complexAnalyticDef_62 (arithmeticAction (ρ false γ).1 (τ false)) (arithmeticAction (ρ false γ).1 (τ false)) (submoduleDef_244 v))) → ∀ τ' ∈ 𝒯, complexAnalyticDef_62 (τ' false) (τ' false) (submoduleDef_244 v) = 0
def IsPolynomialRingsEqPred280 : Prop := F.CanonicalHeights → MatrixLinearNs2372.ComplexAnalyticNs108.LinIndepSubmoduleAbsStruct → IsLinIndepExistsPred20 → IsPolynomialRingsExistsPred428
structure ArtinGaloisNs636 (c₀ : ℕ) (R : CoreArithmeticInjNs2 D g) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝒯 : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ)) (A : Set Γ) (a : MatrixLinearNs2678 g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  lin_indep_exists_lem : ConvexMeasureNs1988 (core_arithmetic_le_lem_14 R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticLtPred ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.matrix_linear_eq_lem_120 γ.1)
  norm_le_lem_740 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.CoreArithmeticNs2664 (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def PolynomialRingsMapsNs : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) k (a : MatrixLinearNs2678 g), a.IsAnalyticLtPred →
  (∀ b, CoreArithmeticNs908 MatrixLinearNs42 k a b → b.IsAnalyticLtPred ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (A : Set Γ) m γ, (∀ δ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.matrix_linear_eq_lem_120 δ.1)) → ConvexMeasureNs104 A m γ → CoreArithmeticNs908 MatrixLinearNs42 (m * (k + 1) + 1) a (a.matrix_linear_eq_lem_120 γ.1)
def IsComplexAnalyticEqPred120 : Prop := complexAnalyticDef_104 → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs
def MatrixLinearNs1840 : Prop := ∀ (D : PolynomialRingsNs280) c₀, ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) Γ 𝒯 A a (Y : ℝ), ArtinGaloisNs636 c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), IsComplexAnalyticMemPred8 D U (τ false) ∧ D.SchemesCurvesNs30 U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.ArtinGaloisNs1668 U (τ' false)
def IsPolynomialRingsEqPred1274 : Prop := F.MatrixLinearNs992 → MatrixLinearNs2372.ComplexAnalyticNs108.IsDiffOnDiffCardEqZeroPred → IsComplexAnalyticExistsPred14 → PolynomialRingsMapsNs → MatrixStruct20 → IsDiffExistsPred6 → IsPolynomialRingsExistsPred428 → MatrixLinearNs1840
def IsMatrixLinearEqPred236 : Prop := F.CanonicalHeights → F.MatrixLinearNs992 → F.PolynomialRingsNs2336 → ComplexAnalyticNs6.MatrixZmodStruct → MatrixLinearNs2372.ComplexAnalyticNs108.MatrixLinearNs1156 → MatrixLinearNs2372.ComplexAnalyticNs108.ComplexAnalyticStruct → complexAnalyticDef_104 → IsMvpolyPolyExpExistsPred14 → IsMvpolyPolyExistsPred142 → IsComplexAnalyticExistsPred14 → IsAnalyticExistsPred10 → IsMvpolyPolyMemPred → IsPolynomialRingsIffPred → IsLinIndepExistsPred20 → MatrixStruct20 →
  ArtinGaloisNs992 → IsPolynomialRingsEqPred1350 → PolynomialRingsMapsNs → MatrixLinearNs1840 → IsMvpolyPolyIdealExistsPred162
theorem matrix_linear_prop_lem_1010 (ht : IsArtinGaloisEqPred492) (sz : ∀ S, IsLogHeightDiscrFinrankExistsPred30 S) (sum_mem_of_ideal_lem_10 : IsPolynomialRingsEqPred322) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (cls : IsFinrankPrimeValExistsPred) (s1 : MatrixLinearNs812 true) (s2 : MatrixLinearNs812 false)
    (matrix_linear_le_lem_378 : IsPolynomialRingsEqPred312) (val_lt_lem_128 : IsFinrankExistsPred106) (mkPlacedTensor : IsMatrixLinearEqPred1402) (matrix_linear_le_lem_2338 : ∀ S, IsFinrankSubmoduleAbsExistsPred S) (S : WittSubspaceNs1120) (e : IsPolynomialRingsEqPred S) : ComplexAnalyticNs108 S :=
  ht S (sz S) (sum_mem_of_ideal_lem_10 core_arithmetic_le_lem_6338 matrix_linear_ne_zero_lem_412 cls s1 s2 S (matrix_linear_le_lem_378 core_arithmetic_le_lem_6338 val_lt_lem_128 mkPlacedTensor S) (matrix_linear_le_lem_2338 S) e)
end PureShimura.MatrixLinearNs1216
