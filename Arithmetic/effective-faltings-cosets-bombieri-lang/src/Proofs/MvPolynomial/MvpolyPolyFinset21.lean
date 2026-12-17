module
public import Proofs.Finset.FinsetSumProd8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly79
public import Proofs.MvPolynomial.MvpolyFinsetEval4

@[expose] public section

namespace AuxNs3019.AuxNs3808

open Polynomial aux_sym_4157

def finsetSumDef_107 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def polyEvalDef_3 : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def mvpolyEvalDef_30 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → mvpolyDef_82 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def auxDef_7851 : Prop := prodDef_47 → finsetSumDef_107

def auxDef_10109 : Prop := AuxNs3019.auxDef_11699 → polyEvalDef_3

def auxDef_7637 : Prop := auxDef_7018 → mvpolyEvalDef_30

end AuxNs3019.AuxNs3808
