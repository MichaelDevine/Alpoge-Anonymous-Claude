import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ArtinGalois.MatrixLinearNs1842SumStruct60
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 IsExpAbsExistsPred ArtinGaloisClosureNs tensor_liouville_le_lem_2 ConvexMeasureNs1988 ConvexMeasureNs104 IsArtinGaloisPropPred116 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open CoreArithmeticNs1418 (E ContainsSpecialLinear)

def IsArtinGaloisExistsPred352 (j b : ℕ) (g r M : ℕ) (P : ArtinGaloisNs1088 (g + r) → ArtinGaloisNs1088 (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y y', PolynomialRingsNs2078 𝔲 →
    PolynomialRingsNs1702 M T k y → PolynomialRingsNs1702 M T' k y' →
    (ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred424 𝔲 (A ^ c) T T') ∧
    (ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ P T T' O ∧
      (T' ∉ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) ∨ WittSubspaceNs24 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred482 𝔲 B T')
def MatrixLinearNs952 (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  PolynomialRingsNs280 I C t S X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, CoreArithmeticNs1612 I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = mvpolyPolyDef_574 (fun i => val ev (T i)) ∧ norm_abs_exists_lem_4 false p.2.1 = T₁ ∧ norm_abs_exists_lem_4 true p.2.1 = T₂ ∧ p.2.2 = S
def IsSubmoduleExistsPred20 : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : IsMultiplicativeSpectrumPoint (g + r)) (N : ℕ) t, AbelianHeightsStruct12 ρ π 𝒯 → PolynomialRingsNs2078 𝔲 → MatrixLinearNs1276 κ → AbelianHeightsNs314 Y κ.1 → b ∈ absDef_574 g r →
  (fun j => cond j (arithmeticAction κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) N →
  MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (zmodDef_96 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * κ * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (s false)) (combinatorics_graph_mem_lem_360 𝔲 (s true))) →
    ∀ α : Bool → IsMultiplicativeSpectrumPoint (g + r), (∀ j, MatrixLinearNs1276 (α j)) → (α true)⁻¹ * κ * α false ∈ artin_galois_eq_lem_4852 g r M →
      CoreArithmeticNs96 (M := M) 𝔲 N B (arithmeticAction (α false)⁻¹.1 (s false)) (arithmeticAction (α true)⁻¹.1 (s true)) (.inl t)
def PrimeCardAbsStruct : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → MatrixLinearNs2372.ComplexAnalyticNs108.IsMatrixLinearExistsPred384 y → 2 ≤ B → (∀ k γ, ConvexMeasureNs104 A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, ArtinGaloisClosureNs K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def IsArtinGaloisExistsPred42 : Prop := ∀ g r, ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (R : G) (N : ℕ), AbelianHeightsStruct12 ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → PolynomialRingsNs660 ((ρ true R).1 - 1) → artin_galois_mem_lem_1100 (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) N → (∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (zmodDef_96 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, combinatoricsGraphDef_32 ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (s true)).normalizer) → CoreArithmeticStruct472 ((N + 2) ^ c) (s true)
def IsMvpolyPolyCardExistsPred16 : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  ConvexMeasureNs1758 c₀ X h S Γ ρ → ∃ s y n β convex_measure_exists_lem_240 T π, ∃ (A : Set Γ) (α : Bool → IsMultiplicativeSpectrumPoint (g + r)), MatrixLinearNs1132 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X s y n β convex_measure_exists_lem_240 T ∧
    AbelianHeightsStruct12 ρ π (mvpoly_poly_ideal_eq_zero_lem_18 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, MatrixLinearNs1276 (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      AbelianHeightsNs314 (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ AbelianHeightsNs314 (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : IsMultiplicativeSpectrumPoint (g + r)) b, MatrixLinearNs1276 κ → IsTendstoMemPred (fun u => norm_abs_exists_lem_4 false (β i u).1) b → IsTendstoMemPred (fun u => norm_abs_exists_lem_4 true (β i u).1) (arithmeticAction κ.1 b) →
      AbelianHeightsNs314 (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ mvpoly_poly_ideal_eq_zero_lem_18 S, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (X ^ c) ∧
      MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (arithmeticAction (α false).1 (a false)) (arithmeticAction (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ mvpoly_poly_ideal_eq_zero_lem_18 S, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 (a false) (a true))) (zmodDef_96 (P false) (P true))
def IsArtinGaloisExistsPred54 : Prop := ∀ g r, ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), PolynomialRingsNs2078 𝔲 → ∀ T ∈ absDef_574 g r, CoreArithmeticStruct472 X T → IsCoreArithmeticExistsPred482 𝔲 (⌊(X + 2) ^ c⌋₊) T
def IsMvpolyPolyExpExistsPred2 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (SchemesCurvesNs400 g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → ConvexMeasureNs1758 c₀ X h S Γ ρ →
  ∃ s y n β convex_measure_exists_lem_240 T, MatrixLinearNs1132 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X s y n β convex_measure_exists_lem_240 T ∧ ∀ (K : ℕ) (κ : Fin n → IsMultiplicativeSpectrumPoint (g + r)) (t : MatrixLinearSizeNs2 g r M), ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧
    (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, PolynomialRingsNs2078 𝔲 →
      Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 false p.2.1)) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 true p.2.1)) →
      CoreArithmeticNs96 𝔲 (X ^ c) B (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (T i) t → ArtinGaloisClosureNs K c fun γ : Γ => ∃ γ', CoreArithmeticNs1194 l t.isLeft (IsIntegralExistsPred ρ (κ i) (T i) γ t)
          (IsIntegralExistsPred ρ (κ i) (T i) γ' t) ∧ submoduleMatrixDef (l ^ n₀) 𝔲 (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) t (IsIntegralExistsPred ρ (κ i) (T i) γ' t)
def IsArtinGaloisExistsPred312 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : CoreArithmeticNs3620 g r 𝕃) (L : ℕ), PolynomialRingsNs280 I C t S X Z T ξ ev N → Odd L → G.ConvexMeasureSitesNs2 I c₀ ξ → (∀ k, G.ζ L k ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧
  (∀ a, MatrixLinearNs2108 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∧ FiniteDimensional (CoreArithmeticNs98 T) (G.K L T ξ) ∧
  Module.finrank (CoreArithmeticNs98 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) ∧ ∀ i, CoreArithmeticNs1650 T (x i) (X ^ c) (2 ^ X ^ c)
def IsMvpolyPolyFinrankExistsPred84 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → MatrixLinearNs952 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : MatrixLinearNs1768 g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), PolynomialRingsNs280 I C t S X Z T ξ ev N → ArtinGaloisNs1958 I c₀ T₁ T₂ S → X ^ c ≤ Z → PolynomialRingsNs2078 𝔲 →
  Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₁) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T₂) → CoreArithmeticNs96 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (CoreArithmeticNs1070 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < CoreArithmeticNs1070 ∧
    CoreArithmeticNs1070 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → X ^ c < l → ∃ (n₀ e : ℕ) (G : CoreArithmeticNs3620 g r 𝕃) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : mvpolyPolyDef_588 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[CoreArithmeticNs98 T] 𝕃)), 0 < n₀ ∧ PolynomialRingsNs280 I C t S X Z T ξ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 N ∧ G.ConvexMeasureSitesNs2 I c₀ ξ ∧
      G.IsArtinGaloisEqPred476 c₀ (T 0) e (l ^ n₀) (val matrix_linear_ne_zero_of_mvpoly_poly_lem_16) T₁ T₂ ∧
      (∀ a, MatrixLinearNs2108 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ mvpolyPolyDef_588 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ mvpolyPolyDef_588 T) ∧
      CoreArithmeticNs82 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (CoreArithmeticNs98 T) (G.K l T ξ) ∧ IsSaturated O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → IsArtinGaloisExistsPred496 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) M) ∧
        (CoreArithmeticNs170 (l ^ n₀) (submoduleMatrixDef (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_coeff_ne_zero_lem O σ) t → tensor_liouville_le_lem_2 (G.K l T ξ) σ ∈ 𝓑)
def IsFinrankExistsPred : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → MatrixLinearNs952 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : MatrixLinearNs1768 g r M m) (c₀ : MatrixLinearNs1568 g M) t
  (T T' : ArtinGaloisNs1088 (g + r)) (𝔲 : Sub r) (k : AlgClosureLoc10) [NumberField k] (y : Fin m → k), ArtinGaloisNs1958 I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → PolynomialRingsNs2078 𝔲 → Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T) = Module.finrank ℚ (combinatorics_graph_mem_lem_360 𝔲 T') → CoreArithmeticNs96 𝔲 (P ^ c) B T T' t ∨
    ConvexMeasureNs1494 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → CoreArithmeticNs3660 (l ^ n) (submoduleMatrixDef (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (matrix_linear_le_lem_562 (l ^ n) c₀ T)
          (matrix_linear_le_lem_562 (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def IsArtinGaloisExistsPred204 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → MatrixLinearNs952 g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y,
  PolynomialRingsNs1702 M T k y → ConvexMeasureNs1494 k (fun O => ¬ IsValExistsPred86 M T O) (ht y / A + A ^ c) ∨ CoreArithmeticStruct472 (A ^ c) T
def IsArtinGaloisLePred60 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → MatrixLinearNs952 g r M R₀ →
  IsArtinGaloisExistsPred352 27 (E 70 R₀) g r M fun _ T' O => IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O
end OptimalSubvarieties.MatrixLinearNs1842
