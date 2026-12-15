module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742

open Matrix

def SumStruct80 : Prop := ∀ (E κ F : Type) [Field F] (k : ℕ) (N : E → κ → F) (col : Fin k → κ),
  IsMatrixLinearNeZeroPred64 N col → ∃ I₀ : Fin k → E, IsSubmoduleMatrixDetExistsPred2 N col I₀ ≠ 0 ∧
    ∃ c : E → Fin k → F, ∀ e q, N e q = ∑ i, c e i * N (I₀ i) q

def FinrankSubmoduleSumStruct6 : Prop := ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (U : Set V) (m : ℕ), Module.finrank F V ≤ m → (0 : V) ∈ U → (∀ (c : F) (u : V), u ∈ U → c • u ∈ U) →
    ∀ w ∈ Submodule.span F U, ∃ u : Fin m → V, (∀ j, u j ∈ U) ∧ ∑ j, u j = w

def MatrixLinearNs2914 : Prop := ∀ (F τ : Type) [Field F] [Fintype τ] [DecidableEq τ] (g k : ℕ)
  (B : τ → Matrix (Fin g) (Fin g) F) (h : Fin k → Fin g → F) (t₀ : τ),
  Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) = ⊤ →
  ∀ t, (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') ∈ Submodule.span F (Set.range
    fun X : τ → (Fin g → F) × (Fin g → F) => Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det)

def MatrixLinearNs482 : Prop := ∀ (F τ : Type) [Field F] [Fintype τ] [DecidableEq τ] (g k : ℕ)
  (B : τ → Matrix (Fin g) (Fin g) F) (h : Fin k → Fin g → F) (t₀ t₁ : τ), t₀ ≠ t₁ → (∀ t, (B t).IsSymm) →
  Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) = ⊤ →
  ∀ (t t' : τ) (C : Matrix (Fin k) (Fin k) F),
    (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') * C * (Matrix.of fun i i' => h i ⬝ᵥ B t' *ᵥ h i') -
      (Matrix.of fun i i' => h i ⬝ᵥ B t' *ᵥ h i') * C * (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') ∈
    Submodule.span F (Set.range fun X : τ → (Fin g → F) × (Fin g → F) => Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then h i' ⬝ᵥ B s *ᵥ (X t).2
        else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs742
