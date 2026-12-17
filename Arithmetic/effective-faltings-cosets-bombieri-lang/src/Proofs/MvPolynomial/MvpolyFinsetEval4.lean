module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly126
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

namespace AuxNs3019.AuxNs3808

open aux_sym_4157 MvPolynomial

def mvpolyFinsetEvalDef_2 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → mvpolyDef_82 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def mvpolyFinsetEvalDef_8 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 * n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N →
    mvpolyDef_82 F → ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ¬ F ∣ G ∧ ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 →
        primeDef_135 (eval x F) → eval x G = 0

def auxDef_12038 : Prop := auxDef_7018 → mvpolyFinsetEvalDef_2

def auxDef_5061 : Prop := auxDef_7018 → mvpolyFinsetEvalDef_8

def auxDef_2038 : Prop := mvpolyFinsetEvalDef → mvpolyFinsetEvalDef_2

def auxDef_13585 : Prop := mvpolyFinsetEvalDef → mvpolyFinsetEvalDef_8

end AuxNs3019.AuxNs3808
