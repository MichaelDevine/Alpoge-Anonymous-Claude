module
public import Proofs.NumberField.NumberFieldPlaceMvpoly29

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409

open MvPolynomial NumberField Height Module aux_sym_5167.AuxNs4620 aux_sym_5167.V.aux_sym_7037

def AuxNs5374 : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, aux_sym_388 s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (AuxStruct9 k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, aux_sym_388 g (mvpolyFinsetDef_17 (n := n) T E i)

def mvpolyFinsetDef_19 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), mvpolyFinsetAevalDef_14 T E ρ → ∃ v, AuxNs332 (mvpolyFinsetDef_17 T E) (finsetDef_245 T ρ x) v

def mvpolyFinsetProdDef_10 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : finsetDef_439 k n T → AuxStruct9 k n T → L), mvpolyFinsetAevalDef_14 T E ρ →
    AuxNs332 (mvpolyFinsetDef_17 T E) (finsetDef_245 T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      matrixDetDef_2 (finsetDef_245 T ρ x) v (aux_sym_5633 T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - aux_decl_388 ρ (a i))⁻¹

def numberFieldFinrankSumDef_2 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (finsetDef_245 T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + sumDef_41 ρ) + n * (k + 2) * finrank ℚ L

end aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs409
