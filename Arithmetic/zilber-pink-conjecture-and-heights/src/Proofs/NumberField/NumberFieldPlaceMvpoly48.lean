module
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.General.AuxLemmas160

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V.aux_sym_7037

def placeMvpolyCardDef (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), AuxNs332 ρ x v →
      aux_sym_6190 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def auxDef_10475 : Prop := placeMvpolyCardDef fun g => aux_sym_8097 3 (10 ^ 15 * (g + 1) ^ 5)

def auxDef_14047 : Prop :=
  AuxNs587 (fun g => aux_sym_8097 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => aux_sym_8097 4 (10 ^ 18 * (g + 1) ^ 10)

end aux_sym_5167.V.AuxNs391
