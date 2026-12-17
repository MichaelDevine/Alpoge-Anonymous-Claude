module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs4
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly65

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField aux_sym_5167.V
open AuxNs3019.AuxNs6255 (AuxNs699)

def derivationAlgHomDef_6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, AuxNs19 k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def AuxNs3533 : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def AuxNs6596 : Prop := derivationAlgHomDef_6 → AuxNs3533 → aux_sym_280

def AuxNs6182 : Prop := AuxNs5580 → AuxNs3611 → AuxNs6054 → AuxNs3721 → derivationAlgHomDef_6

end aux_sym_5167.aux_sym_9420
