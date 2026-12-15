module
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open AbcStatement NumberField Height MvPolynomial Arithmetic2.V.EffectiveForm

def IsMvpolyPolyInfPlaceNeZeroPred2 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), Tangent2 ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def IsWittSubspaceEqPred1190 : Prop := IsMvpolyPolyInfPlaceNeZeroPred2 fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)

def IsWittSubspaceEqPred1576 : Prop :=
  WittSubspaceNs100 (fun g => tower 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => tower 4 (10 ^ 18 * (g + 1) ^ 10)

end Arithmetic2.V.WittSubspaceNs66
