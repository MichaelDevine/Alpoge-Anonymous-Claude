import Proofs.PolynomialRings.UniformPoints2CoreArithmeticNs172

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField DynamicalSetting GT
open UniformBounds.GeneralPosition (CutOutInWeight points_2)

def CoreArithmeticEvalNs {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ CoreArithmeticNs172 σ k W
def IsPolynomialRingsEqPred2 : Prop := Uniformly fun σ B K X => CoreArithmeticEvalNs σ X → CoreArithmeticNs198 B K X
def PolynomialRingsNs12 : Prop := Uniformly fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ¬ CoreArithmeticEvalNs σ Z
def WittSubspaceNs138 : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → GeneralType k K → CoreArithmeticNs172 σ k K
def IsMvpolyPolyFinrankEventuallyPred : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → UniformBounds.CoreArithmeticNs184 K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | Regular2 D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | Regular2 D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def IsPolynomialRingsEqPred982 : Prop := IsPolynomialRingsEqPred2 ∧ PolynomialRingsNs12 ∧ WittSubspaceNs138 ∧ IsMvpolyPolyFinrankEventuallyPred
end UniformPoints2
