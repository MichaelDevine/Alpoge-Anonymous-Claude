module
public import Proofs.Prime.PrimeFinsetSum
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019 Polynomial

def polyFinsetEvalDef_8 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (finsetProdDef_24 S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def AuxNs546 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → aux_sym_9553 k * finsetProdDef_24 S k ≤ (∏ p ∈ S with p.Prime, p) * k

def polyEvalDef_15 : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def auxDef_9606 : Prop := AuxNs546 → polyEvalDef_15 → polyEvalDef_38 → polyFinsetEvalDef_8

end aux_sym_5167.AuxNs3164
