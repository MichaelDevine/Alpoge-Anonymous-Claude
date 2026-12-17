import Proofs.NumberField.NumberFieldMvpolyFinset21
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly139
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs10

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs6735
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

structure AuxNs302 (g : ℕ) (X : AuxStruct16) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, aux_sym_9536 g y (c j)) ∧ (∀ l, aux_sym_9536 g y (w l)) ∧ ∀ i, aux_sym_9536 g y (X.T i)

variable (G : ℕ → ℕ)

end aux_sym_5167.V.aux_sym_7037.Field
