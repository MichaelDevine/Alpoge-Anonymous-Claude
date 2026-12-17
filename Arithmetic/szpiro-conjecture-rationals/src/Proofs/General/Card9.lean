import Proofs.MvPolynomial.MvpolyLogNnrealDefs
import Proofs.Finset.LogFinsetCard3

namespace aux_sym_5167.aux_sym_10514.AuxNs3032

@[reducible] def auxDef_5075 (a : ℕ) : AuxNs32 where
  sz := AuxNs258.auxDef_11267 a
  aux_sym_7269 k := by
    have h : (2 * k + 2) ^ 8 ≤ AuxNs258.auxDef_11267 a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  aux_sym_7090 d n M := min (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_5025 d n M)
  aux_sym_6022 _ _ _ := min_le_right _ _

def auxDef_1878 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @AuxNs6177 (auxDef_5075 a) ι κ φ _ _ _ n s k

end aux_sym_5167.aux_sym_10514.AuxNs3032
