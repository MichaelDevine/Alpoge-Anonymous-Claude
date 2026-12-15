import Proofs.WittSubspace.AbelianHeightsStateNsMvpolyPolyFin
import Proofs.AbelianHeights.AbcStatementNaturalRadical

namespace Arithmetic2.ArtinGaloisNs2842
def abelianHeightsDef_484 (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def polynomialRingsDef_354 (n : ℕ) : ℕ := abelianHeightsDef_484 (2 * n + 1) (6 * n + 6) ^ 4
end Arithmetic2.ArtinGaloisNs2842

noncomputable section
namespace Arithmetic2.ArtinGaloisNs2842
open NumberField Height MvPolynomial Module AbelianHeightsStateNs

def IsMvpolyPolyNeZeroPred52 {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : WittSubspaceNs30 F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → ConvexMeasureConeNs6 ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.value_2 a b x y = x b ^ (s.W + s.k) * s.value_2 a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.value_2 a b x (y + t • x) = s.value_2 a b x y

def ConvexMeasureNs48 (combinatoricsGraphDef_72 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : WittSubspaceNs30 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → combinatoricsGraphDef_72 ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → IsMvpolyPolyNeZeroPred52 s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvpolyPolyStruct386 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) Λ z +
        A n * (coeffHeight ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def Uniform2 : Prop := ∃ A C, ConvexMeasureNs48 True Set.univ A C C
def MatrixLinearNs1664 : Prop := ∀ d, ∃ A C, ConvexMeasureNs48 True {d} A (fun _ _ => 1) C
def PolynomialRingsNs966 : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ ConvexMeasureNs48 False Set.univ A C C
def AllDegreesForm : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), ConvexMeasureNs48 True Set.univ A (fun n _ => B n) C

def CombinatoricsGraphNs612 : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, AbcStatement.ht (f.coeff α) ≤ H) →
    (∀ i α, AbcStatement.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, AbcStatement.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def IsMvpolyPolyFinrankExistsPred28 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, AbcStatement.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ abelianHeightsDef_484 q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, AbcStatement.ht (x i) ≤ abelianHeightsDef_484 q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def IsArtinGaloisEqPred750 : Prop := CombinatoricsGraphNs612 → IsMvpolyPolyFinrankExistsPred28

def IsMvpolyPolyCoeffExistsPred40 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, AbcStatement.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → AbcStatement.ht (φ (monomial α 1)) ≤ (q + n + 1) * abelianHeightsDef_484 q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def IsArtinGaloisEqPred1682 : Prop := IsMvpolyPolyFinrankExistsPred28 → IsMvpolyPolyCoeffExistsPred40

def IsMvpolyPolyFinrankExistsPred104 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : WittSubspaceNs30 F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → IsMvpolyPolyNeZeroPred52 s ρ → ∃ s' : WittSubspaceNs30 F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      IsMvpolyPolyNeZeroPred52 s' ρ ∧ coeffHeight s'.σ ≤ polynomialRingsDef_354 n * (coeffHeight ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def IsArtinGaloisEqPred352 : Prop := IsMvpolyPolyCoeffExistsPred40 → IsMvpolyPolyFinrankExistsPred104

def IsPolynomialRingsEqPred1532 : Prop := IsMvpolyPolyFinrankExistsPred104 → ∀ combinatoricsGraphDef_72 𝒟 A B C, IsMvpolyPolyLogHeightExistsPred44 combinatoricsGraphDef_72 𝒟 A B C →
  ConvexMeasureNs48 combinatoricsGraphDef_72 𝒟 (fun n => A n * (polynomialRingsDef_354 n + 1)) B C

end Arithmetic2.ArtinGaloisNs2842
