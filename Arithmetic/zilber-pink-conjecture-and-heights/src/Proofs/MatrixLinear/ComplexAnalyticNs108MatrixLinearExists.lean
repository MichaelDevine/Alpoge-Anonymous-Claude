import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def IsMatrixLinearExistsPred384 {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def matrix_linear_prop_of_prime_lem_26 {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def MvpolyPolyCardStruct44 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → IsMatrixLinearExistsPred384 y → P.totalDegree ≤ m → (∃ γ, eval (matrix_linear_prop_of_prime_lem_26 (y γ)) P ≠ 0) →
    ∃ γ, ConvexMeasureNs104 A ((m + 1) ^ Fintype.card p) γ ∧ eval (matrix_linear_prop_of_prime_lem_26 (y γ)) P ≠ 0
def MatrixLinearStruct284 : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), IsMatrixLinearExistsPred384 y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def MatrixStruct18 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → IsMatrixLinearExistsPred384 y → ∃ w : Fin K → G,
    (∀ j, ConvexMeasureNs104 A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, matrix_linear_prop_of_prime_lem_26 (y γ) ∈ Submodule.span ℚ ((fun j => matrix_linear_prop_of_prime_lem_26 (y (w j))) '' s)
def IsMatrixLinearEqPred420 : Prop := MvpolyPolyCardStruct44 → MatrixLinearStruct284 → MatrixStruct18
def LinIndepSubmoduleAbsStruct : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, matrix_linear_prop_of_prime_lem_26 z ∈ Submodule.span ℚ (matrix_linear_prop_of_prime_lem_26 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def IsPolynomialRingsIffPred : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → PlacedSiteTensor g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → IsMatrixLinearExistsPred384 y → 2 ≤ B → (∀ k γ, ConvexMeasureNs104 A k γ → AbelianHeightsNs314 (B ^ (k + 1)) (y γ)) →
  ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ φ : PlacedSiteTensor g ℤ →+ PlacedSiteTensor g ℤ,
    (∀ γ, CoreArithmeticNs1746 l (φ (y γ))) ∨ ArtinGaloisClosureNs K c fun γ => CoreArithmeticNs1746 l (φ (y γ))
def IsMatrixLinearEqPred1732 : Prop := MatrixStruct18 → LinIndepSubmoduleAbsStruct → IsPolynomialRingsIffPred
def IsMatrixLinearEqPred1402 : Prop := ∀ g, (∀ γ δ : IsMultiplicativeSpectrumPoint g, complexAnalyticDef_70 (γ * δ) = complexAnalyticDef_70 γ * complexAnalyticDef_70 δ) ∧ complexAnalyticDef_70 (1 : IsMultiplicativeSpectrumPoint g) = 1 ∧
  (∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 4 γ.1 1 → CoreArithmeticNs1746 4 (complexAnalyticDef_70 γ - 1)) ∧ (∀ x : AbelianHeightsNs14 g ℤ, submoduleDef_244 (complexAnalyticDef_68 x) = complexAnalyticDef_68 (toR (combinatoricsGraphDef_32 x))) ∧
  (∀ x : AbelianHeightsNs14 g ℝ, (complexAnalyticDef_68 x).map ofReal = complexAnalyticDef_68 (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : PlacedSiteTensor g R) A, matrix_linear_exists_lem_20 (y * z) A = matrix_linear_exists_lem_20 y (matrix_linear_exists_lem_20 z A)) ∧
    (∀ y z : PlacedSiteTensor g R, (∀ A, matrix_linear_exists_lem_20 y A = matrix_linear_exists_lem_20 z A) → y = z) ∧ (∀ x A : AbelianHeightsNs14 g R, matrix_linear_exists_lem_20 (complexAnalyticDef_68 x) A = x * A - A * x) ∧
    (∀ (γ : IsMultiplicativeSpectrumPoint g) (A : AbelianHeightsNs14 g R), matrix_linear_exists_lem_20 ((complexAnalyticDef_70 γ).map (Int.cast : ℤ → R)) A = complexAnalyticDef_136 R γ A ∧
      (complexAnalyticDef_70 γ).map (Int.cast : ℤ → R) * complexAnalyticDef_68 A = complexAnalyticDef_68 (complexAnalyticDef_136 R γ A) * (complexAnalyticDef_70 γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : AbelianHeightsNs14 g R →ₗ[R] PlacedSiteTensor g R, ∀ x, φ x = complexAnalyticDef_68 x) ∧
    (∀ x y : AbelianHeightsNs14 g R, complexAnalyticDef_68 (x * y - y * x) = complexAnalyticDef_68 x * complexAnalyticDef_68 y - complexAnalyticDef_68 y * complexAnalyticDef_68 x) ∧
    ∀ a : AbelianHeightsNs14 g R, a * a = -1 → complexAnalyticDef_62 a a * (complexAnalyticDef_62 a a ^ 2 + 4) * (complexAnalyticDef_62 a a ^ 2 + 16) = 0
def IsLinIndepExistsPred20 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G) (y : PlacedSiteTensor g ℤ) (B : ℝ), 2 ≤ B →
  AbelianHeightsNs314 B y → (∀ a ∈ A, AbelianHeightsNs314 B (σ a).1 ∧ AbelianHeightsNs314 B (σ a)⁻¹.1 ∧ AbelianHeightsNs314 B (σ' a).1 ∧ AbelianHeightsNs314 B (σ' a)⁻¹.1) →
  (∀ k γ, ConvexMeasureNs104 A k γ → AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) ∧ AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (complexAnalyticDef_70 (σ γ)) ∧
    AbelianHeightsNs314 ((B ^ c) ^ (k + 1)) (complexAnalyticDef_70 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, ConvexMeasureNs104 A c (w i)) ∧
    LinearIndependent ℝ (fun i => submoduleDef_244 (complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      submoduleDef_244 (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) ∈ submoduleDef_294 (Set.range fun i => complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹)
def IsMatrixLinearEqPred576 : Prop := IsMatrixLinearEqPred1402 → IsLinIndepExistsPred20
def LinIndepSubmoduleMatrixStruct4 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def CoreArithmeticNs3752 (g : ℕ) (R : Type) [CommRing R] : PlacedSiteTensor g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def matrixLinearDef_164 {R : Type} [CommRing R] (y z : PlacedSiteTensor g R) : R := (y * CoreArithmeticNs3752 g R * zᵀ * CoreArithmeticNs3752 g R).trace
def matrixLinearDef_320 (a : AbelianHeightsNs14 g ℝ) : Module.End ℝ (PlacedSiteTensor g ℝ) := 1 + (1 / 24 : ℝ) • (complexAnalyticDef_62 a a ^ 2 * (complexAnalyticDef_62 a a ^ 2 + 16))
def IsMatrixLinearExistsPred240 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ absDef_314 g, ∃ H : PlacedSiteTensor g ℝ, H.PosDef ∧
  (∀ y z, matrixLinearDef_164 y (matrixLinearDef_320 (artinGaloisDef_132 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (B ^ 2) H ∧ AbelianHeightsNs314 (B ^ 2) H⁻¹) ∧
  ∀ A B : AbelianHeightsNs14 g ℝ, (fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ * J (Fin g) ℝ).trace
def IsMatrixLinearEqPred1796 : Prop := coefficientNorm → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred240
def IsMatrixLinearExistsPred254 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, ArtinGaloisNs1668 𝔩 τ → MatrixLinearNs80 𝔩 N v → complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ) (submoduleDef_244 v) = 0 ∧
  (∀ y, matrixLinearDef_164 (y * submoduleDef_244 v - submoduleDef_244 v * y) (matrixLinearDef_320 (artinGaloisDef_132 τ) (y * submoduleDef_244 v - submoduleDef_244 v * y)) ≤ 4 * N ^ 2 * matrixLinearDef_164 y (matrixLinearDef_320 (artinGaloisDef_132 τ) y)) ∧
  (∀ B, 1 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (C * N * B ^ 4) v) ∧ (∀ x, complexAnalyticDef_62 x x (submoduleDef_244 v) = 0 → x ∈ matrixLinearDef_666 𝔩.normalizer) ∧
  ∀ (α : IsMultiplicativeSpectrumPoint g) h_step_hyp_27536, CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔩 h_step_hyp_27536 → MatrixLinearNs80 h_step_hyp_27536 N (complexAnalyticDef_70 α * v * complexAnalyticDef_70 α⁻¹)
def IsMatrixLinearEqPred812 : Prop := coefficientNorm → ArtinGaloisNs1838 → ConvexMeasureNs386 → MatrixLinearNs992 → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred240 → IsMatrixLinearExistsPred254
def IsLinIndepExistsPred6 : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → PlacedSiteTensor g ℤ) (B : ℝ), ArtinGaloisNs1668 𝔩 τ → MatrixLinearNs80 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, AbelianHeightsNs314 B (x i)) → LinearIndependent ℝ (fun i => submoduleDef_244 (x i)) →
  Stab (complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)) (Set.range x) → (∀ y ∈ submoduleDef_294 (Set.range x), y * submoduleDef_244 v = submoduleDef_244 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, CoreArithmeticNs1746 l (x i * v - v * x i)) → l ∣ m
def IsMatrixLinearEqPred1386 : Prop := LinIndepSubmoduleMatrixStruct4 → IsMatrixLinearExistsPred240 → IsMatrixLinearExistsPred254 → IsLinIndepExistsPred6
def IsAbsMemPred32 : Prop := ∀ g, (∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, artinGaloisDef_132 τ * artinGaloisDef_132 τ' = artinGaloisDef_132 τ' * artinGaloisDef_132 τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯, ConvexMeasureNs1988 ρ 𝒯 → ConvexMeasureNs1988 ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ absDef_314 g}) ∧
    ∀ i j (Λ : Set (PlacedSiteTensor g ℤ)), (∀ γ, ∀ y ∈ Λ, complexAnalyticDef_70 (ρ j γ) * y * complexAnalyticDef_70 (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      complexAnalyticDef_62 (artinGaloisDef_132 (τ j)) (artinGaloisDef_132 (τ i)) (submoduleDef_244 y) ∈ submoduleDef_294 Λ → ∀ γ, complexAnalyticDef_62 (artinGaloisDef_132 (τ j)) (artinGaloisDef_132 (τ i)) (submoduleDef_244 (complexAnalyticDef_70 (ρ j γ) * y * complexAnalyticDef_70 (ρ i γ)⁻¹)) ∈ submoduleDef_294 Λ
def IsMatrixLinearEqPred902 : Prop := coefficientNorm → ArtinGaloisNs94 → IsMatrixLinearEqPred1402 → IsAbsMemPred32
def Core {G : Type} [Group G] (σ : G →* IsMultiplicativeSpectrumPoint g) (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop :=
  ∃ x : AbelianHeightsNs14 g ℝ, PolynomialRingsNs660 x ∧ (∀ γ, complexAnalyticDef_136 ℝ (σ γ) x ∈ matrixLinearDef_666 𝔥.normalizer) ∧ x * artinGaloisDef_132 τ ≠ artinGaloisDef_132 τ * x
def PolynomialRingsNs1658 {G : Type} [Group G] (σ : G →* IsMultiplicativeSpectrumPoint g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, AbelianHeightsNs314 B (σ a).1 ∧ AbelianHeightsNs314 B (σ a)⁻¹.1
def ArtinGaloisNs1956 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, ConvexMeasureNs1988 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, PolynomialRingsNs1658 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, ArtinGaloisNs1668 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : PlacedSiteTensor g ℤ), (∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def IsMatrixLinearEqPred698 : Prop := coefficientNorm → IsMatrixLinearEqPred1402 → IsLinIndepExistsPred20 → IsMatrixLinearExistsPred254 → IsLinIndepExistsPred6 → IsAbsMemPred32 → ArtinGaloisNs1956
def ArtinGaloisNs2232 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  ConvexMeasureNs1988 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → PolynomialRingsNs1658 (ρ false) A B → AbelianHeightsNs314 B (complexAnalyticDef_68 ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PolynomialRingsNs660 ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, ArtinGaloisNs1668 𝔥 (s false) →
  MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def IsMatrixLinearEqPred1678 : Prop := coefficientNorm → IsMatrixLinearEqPred1402 → IsLinIndepExistsPred20 → IsMatrixLinearExistsPred254 → IsLinIndepExistsPred6 → ArtinGaloisNs2232
def IsPolynomialRingsEqPred1350 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 𝔥 h_step_hyp_41076 (N : ℕ), ConvexMeasureNs1988 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, IsComplexAnalyticMemPred8 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → IsComplexAnalyticMemPred8 h_step_hyp_41076 (τ false) → SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N →
  ArtinGaloisNs1668 h_step_hyp_41076 (s false) → ConvexMeasurePermNs (s false) ((N + 2) ^ c)
def IsMatrixLinearEqPred136 : Prop := coefficientNorm → ArtinGaloisNs94 → ArtinGaloisNs1838 → ConvexMeasureNs386 → MatrixLinearNs992 → MatrixLinearNs2856 → PolynomialRingsNs1912 → ArtinGaloisNs2432 → PolynomialRingsNs2336 → CardStruct106 → IsPolynomialRingsEqPred1350
end MatrixLinearNs2372.ComplexAnalyticNs108
