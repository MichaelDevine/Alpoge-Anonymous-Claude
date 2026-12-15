import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.MatrixLinear.PureShimuraLinIndepCard
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372 (ConvexMeasureNs1122 ex)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4 ackermannBound IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 ComplexAnalyticNs22)
open MvPolynomial

def IsDerivEqZeroPred8 {X κ : Type} [Fintype κ] {N : ℕ} (φ : (Fin N → ℂ) → X) (f : κ → X → ℂ) : Prop :=
  Function.Injective (fderiv ℂ (fun w : Fin (N + 1) → ℂ => fun i => (1 + w 0) * f i (φ (Fin.tail w))) 0)
structure CompactSubmoduleStruct (X : Type) (N : ℕ) where
  R : ℕ → Submodule ℂ (X → ℂ)
  J : ℕ → Submodule ℂ (X → ℂ)
  ι : Type
  fin : Finite ι
  K : ι → Set (Fin N → ℂ)
  O : ι → Set (Fin N → ℂ)
  G : ι → Set (Fin N → ℂ)
  π : ι → (Fin N → ℂ) → X
  l : ι → (Fin N → ℂ) → ℂ
  r : ℕ
  t : Fin r → X → ℂ
  one : 1 ∈ R 0 ∧ ∀ i, t i ∈ R 1
  top : ∀ a, IsCompact (K a) ∧ IsOpen (O a) ∧ K a ⊆ O a ∧ O a ⊆ closure (G a) ∧ ∀ p ∈ G a, l a p ≠ 0
  ext : ∀ a j, ∀ f ∈ R j, ∃ F, AnalyticOnNhd ℂ F (O a) ∧ (∀ p ∈ O a ∩ G a, F p = l a p ^ j * f (π a p)) ∧
    (f ∈ J j → ∀ p ∈ O a \ G a, F p = 0)
  polynomial_rings_iff_lem_290 : ∀ x, ∃ a, ∃ p ∈ K a ∩ G a, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ j, ∀ f ∈ R j, f x = μ ^ j * f (π a p)
  low : ∃ ε > 0, ∀ a, ∀ p ∈ K a ∩ G a, ε ≤ ‖l a p‖ * ‖fun i => t i (π a p)‖
structure ArtinGaloisNs142 (X : Type) (N : ℕ) extends CompactSubmoduleStruct X N where
  φ : X → (Fin N → ℂ) → X
  ne : Nonempty X
  mul : ∀ i j, J j ≤ R j ∧ ∀ f ∈ R i, (∀ g ∈ R j, f * g ∈ R (i + j) ∧ (f * g = 0 → f = 0 ∨ g = 0)) ∧ ∀ g ∈ J j, f * g ∈ J (i + j)
  loc : ∀ x, φ x 0 = x ∧ ∀ j, ∀ f ∈ R j, AnalyticAt ℂ (fun v => f (φ x v)) 0
  pt : ∀ x, (∃ j, ∃ χ ∈ J j, χ x ≠ 0) ∧ ∃ j, ∃ f : Fin (N + 1) → X → ℂ, 0 < j ∧ (∀ i, f i ∈ R j) ∧ IsDerivEqZeroPred8 (φ x) f
  wr : ∀ j (f : Fin (N + 1) → X → ℂ), (∀ i, f i ∈ R j) → ∃ e, ∃ w ∈ R e, ∀ x, w x ≠ 0 ↔ IsDerivEqZeroPred8 (φ x) f

def IsFinrankNormExistsPred4 : Prop := ∀ X N (A : CompactSubmoduleStruct X N), ∃ C : ℕ, ∀ j, Module.Finite ℂ (A.R j) ∧ Module.finrank ℂ (A.R j) ≤ C * (j + 1) ^ N ∧
  ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j
def MvpolyPolySubmoduleStruct14 : Prop := ∀ (X : Type) (r : ℕ) (t : Fin r → X → ℂ), ∃ (m : ℕ) (η : Fin m → X → ℂ) (C : ℝ),
  (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
    ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → (∀ x, eval (fun i => η i x) P = 0) → P = 0
def MvpolyPolyIdealStruct188 : Prop := ∀ (κ : Type) [Fintype κ] (m : ℕ) (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ) (i : Fin m → κ) (j : κ)
  (C : ℝ) (e : ℕ), P.IsPrime → h ∉ P → (∀ Q, rename i Q ∈ P → Q = 0) →
    (∀ z ∈ zeroLocus ℂ P, eval z h ≠ 0 → ‖z j‖ ≤ C * ‖z ∘ i‖ ^ e) →
    ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P
def IsComplexAnalyticEqPred36 : Prop := MatrixLinearNs2372.F.InjStruct50 → MvpolyPolyIdealStruct188
def IsNormExistsPred40 : Prop := ∀ X N (A : ArtinGaloisNs142 X N) (κ : Type) [Fintype κ] (b : κ → ℕ) (u : κ → X → ℂ) (c : κ) (j : ℕ) (κ' : Type) [Fintype κ']
  (i : κ' → κ), (∀ k, u k ∈ A.R (b k)) → u c ∈ A.J (b c) → 0 < j → (∀ k, b (i k) = j) →
    (∃ C : ℝ, ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) → (∀ x, u c x ≠ 0 → IsDerivEqZeroPred8 (A.φ x) (u ∘ i)) →
    let S := {z : κ → ℂ | ∃ (s : ℂ) (x : X), z = fun k => s ^ b k * u k x}
    (vanishingIdeal ℂ S).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ S), z c ≠ 0 → z ∈ S
def IsComplexAnalyticEqPred20 : Prop := MatrixLinearNs2372.MvpolyPolyIdealStruct116 → IsFinrankNormExistsPred4 → IsNormExistsPred40
def PolySeparableInjStruct : Prop := ∀ X N (A : ArtinGaloisNs142 X N), ∃ e, ∀ j, e ≤ j →
  A.R (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.R j ∧ A.J (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.J j
def IsMatrixLinearEqPred1582 : Prop := IsFinrankNormExistsPred4 → MvpolyPolySubmoduleStruct14 → MvpolyPolyIdealStruct188 → IsNormExistsPred40 → PolySeparableInjStruct
def IsMvpolyPolyIffPred : Prop := ∀ X N (A : ArtinGaloisNs142 X N), ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))), 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  MatrixLinearNs2372.F.ArtinGaloisNs80 Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, IsDerivEqZeroPred8 (A.φ x) fun i y => θ y i
def IsComplexAnalyticEqPred144 : Prop := IsFinrankNormExistsPred4 → IsNormExistsPred40 → PolySeparableInjStruct → IsMvpolyPolyIffPred
def IsComplexAnalyticIffPred6 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) U y, 0 < M → 3 ∣ M → D.ArtinGaloisNs1668 U y → ∃ (k : ℕ) (A : CompactSubmoduleStruct (D.submoduleAbsDef U y) (D.finrankDef_12 U y)), 0 < k ∧
  ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.ArtinGaloisNs1316 M (k * j) f ∧ φ = fun x => f x.1) ∧
    (φ ∈ A.J j ↔ ∃ f, D.ArtinGaloisNs1316 M (k * j) f ∧ (∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → MatrixLinearNs2538 D (k * j) (idealIdealDef D γ (k * j) f)) ∧ φ = fun x => f x.1)
def IsComplexAnalyticEqPred160 : Prop := IsArtinGaloisExistsPred504 → N.PolynomialRingsMapsNs → N.IsArtinGaloisExistsPred448 → N.IsAbsExistsPred366 → IsSumEventuallyPred → F.CanonicalHeights → F.MatrixLinearNs992 → F.MatrixLinearNs2856 → F.PolynomialRingsNs2336 → F.IsAbsLtPred10 → IsDiffAbsExistsPred → IsTensorLiouvilleIffPred8 → IsTensorLiouvilleExistsPred30 → IsAnalyticCompactExpExistsPred → IsComplexAnalyticIffPred6
def IsComplexAnalyticEqPred216 : Prop := F.MatrixLinearNs992 → IsTensorLiouvilleIffPred8 → MatrixLinearNs1270 → IsComplexAnalyticIffPred6 → IsFinrankNormExistsPred4 → F.IsLinIndepCardExistsPred
def IsArtinGaloisEqPred84 : Prop := IsArtinGaloisExistsPred504 → N.PolynomialRingsMapsNs → N.IsArtinGaloisExistsPred448 → F.CanonicalHeights → F.MatrixLinearNs992 → ComplexAnalyticNs6.IsDiffExistsPred10 → ComplexAnalyticNs6.ArtinGaloisStruct8 → ComplexAnalyticNs6.IsMatrixDetDerivEqPred → IsDiffAbsExistsPred → IsTensorLiouvilleIffPred8 → MatrixLinearNs1270 → IsTensorLiouvilleExistsPred30 → IsAnalyticCompactExpExistsPred → IsArtinGaloisEqPred1510 → IsComplexAnalyticIffPred6 →
  IsMvpolyPolyIffPred → IsConvexMeasureEqPred2

end PureShimura.CombinatoricsGraphNs1064
