import Proofs.IntermediateField.IntermediateFieldValuationDerivation16

set_option autoImplicit false
namespace aux_sym_3197
open IntermediateField aux_sym_9017 Set

def Integral (k : Type) {Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (b : β → Ω) (J : Set ι) (y : ι → Ω) : Prop :=
  ∀ O : ValuationSubring Ω, IsDiscreteValuationRing O → (∀ c : k, algebraMap k Ω c ∈ O) → (∀ i, b i ∈ O) → aux_sym_10349 J O.valuation y
def AuxNs4750 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG →
  ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω), (∃ j ∈ J, x j ≠ 0) → derivationDef_12 Ω J x →
    (∀ G : Finset R, ∃ p : R → Ω, aux_sym_3628 Ω G p ∧ Integral k b J (p ∘ x)) → ∃ K : IntermediateField k R, K.FG ∧ adjoin Ω (K : Set R) = ⊤ ∧
      Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, aux_sym_3628 Ω G p → Integral k b J (p ∘ x) → p a ∈ range (algebraMap k Ω)

end aux_sym_3197
