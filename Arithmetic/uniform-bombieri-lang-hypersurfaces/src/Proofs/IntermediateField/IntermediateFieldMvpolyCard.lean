import Proofs.General.AuxModule88
import Proofs.General.AuxLemmas343
import Proofs.NumberField.NumberFieldFinrank
import Proofs.NumberField.NumberFieldMvpolyFinrankDefs3
import Proofs.NumberField.NumberFieldMvpolyPoly23
import Proofs.General.AuxModule83
import Proofs.Galois.GaloisIntermediateFieldValuationEq
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq6
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq8
import Proofs.NumberField.NumberFieldPlaceValuation
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly23
import Proofs.NumberField.NumberFieldMvpolyPoly49
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank7
import Proofs.General.AuxLemmas1076
import Proofs.MvPolynomial.MvpolySubfieldCoeff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe6
import Proofs.NumberField.NumberFieldMvpolyMatrix
import Proofs.Valuation.ValuationMvpolyMatrix
import Proofs.Derivation.DerivationMvpolyDetNeZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.B
open MvPolynomial IntermediateField Module aux_sym_10583 AuxNs aux_sym_10004 AuxNs6818.aux_sym_6058 aux_sym_1217.aux_sym_7037 aux_sym_1217.AuxNs333 Height
open Fintype (card)
noncomputable section

def auxDef_3761 : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, aux_sym_388 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), mvpolyAevalDef_79 Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ aux_sym_388 (auxDef_6344 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), mvpolyAevalDef_79 Y c → aeval c μ = 0
def mvpolyOptionAevalDef_9 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ aux_sym_6190 k t → aux_sym_9536 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, aux_sym_388 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def mvpolyCardDef_10 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | aux_sym_388 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def AuxStruct302 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, aux_sym_9536 g y (w l)
def auxDef_9491 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  AuxStruct302 g y w → AuxNs6360 g w a → aux_sym_9536 (T 8 g) y a
def auxDef_4396 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), AuxStruct302 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, aux_sym_388 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end AuxNs3482.B
