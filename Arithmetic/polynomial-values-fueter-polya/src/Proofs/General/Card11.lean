import Proofs.MvPolynomial.MvpolyLogNnrealDefs2
import Proofs.General.AuxLemmas484

namespace aux_sym_5167.aux_sym_10514.AuxNs302

@[reducible] def auxDef_10209 (a : ℕ) : AuxNs32 where
  sz := AuxStruct14.auxDef_11267 a
  aux_sym_7269 k := by
    have h : (2 * k + 2) ^ 8 ≤ AuxStruct14.auxDef_11267 a k :=
      Nat.pow_le_pow_right (by omega) ((show 8 ≤ 3 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega

def auxDef_1878 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @AuxNs6177 (auxDef_10209 a) ι κ φ _ _ _ n s k

end aux_sym_5167.aux_sym_10514.AuxNs302
