import Proofs.ArtinGalois.GeneralPositionCutOutIn

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField DynamicalSetting GT
open UniformBounds.GeneralPosition (CutOutInWeight points_2)

def CoreArithmeticNs172 (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ Regular2 D m g ∧ ∀ i, Regular2 D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def Dominates (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ CoreArithmeticNs172 σ k W
def CoreArithmeticNs198 (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points_2 K X, eval x P = 0
end
def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight σ X → p σ (G σ) (K : Set k) X

def Uniform2 : Prop := Uniformly fun σ B K X => Dominates σ X → CoreArithmeticNs198 B K X
def Smooth2 : Prop := Uniformly fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → CoreArithmeticNs198 B K X
def CombinatoricsGraphNs30 : Prop := ∀ μ : ℕ → ℕ, Computable μ → Uniformly fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, CutOutInWeight e Z ∧ ¬ Dominates (μ e) Z
def Count2 : Prop := Uniformly fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → CoreArithmeticNs172 σ k (adjoin k (Set.range ξ))) → (points_2 K X).encard ≤ B

def Quantitative : Prop := Uniform2 ∧ Smooth2 ∧ CombinatoricsGraphNs30 ∧ Count2
end UniformPoints2
