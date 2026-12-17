module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

def auxDef_333 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def auxDef_10591 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def mvpolyPolyCoeffDef_12 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (x : E.K), aux_sym_9536 g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), aux_sym_388 g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, aux_sym_388 (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def mvpolyPolyCoeffDef_9 : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, aux_sym_388 g (W.coeff i)) → ∀ j, aux_sym_388 ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def mvpolyCardSumDef_3 : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, aux_sym_388 s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def AuxNs675 : Prop := mvpolyPolyCoeffDef_9 → mvpolyCardSumDef_3 →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, aux_sym_388 g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, aux_sym_388 (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → aux_sym_6190 (auxDef_10591 g) z

def auxDef_3099 : Prop := ∀ G G', Lift G G' → ∀ g, auxDef_10591 g ≤ G' g

def auxDef_11637 : Prop := mvpolyPolyCoeffDef_12 → mvpolyPolyCoeffDef_9 → mvpolyCardSumDef_3 → AuxNs675 → auxDef_3099 → auxDef_9069

end aux_sym_5167.V.aux_sym_7037.AuxNs32
