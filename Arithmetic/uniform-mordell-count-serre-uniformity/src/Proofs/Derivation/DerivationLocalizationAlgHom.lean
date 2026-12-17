module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open AuxNs3019.AuxNs6255 (AuxNs699)
open scoped TensorProduct

def AuxNs6409 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  AuxNs699 k K → IsDomain (L ⊗[k] K)

def AuxNs6608 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  AuxNs699 k K → ∀ [IsDomain (L ⊗[k] K)], AuxNs699 L (FractionRing (L ⊗[k] K))

def AuxNs6546 : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  [IsDomain (L ⊗[k] K)] (D₁ : Derivation k L L) (D₂ : Derivation k K K),
    ∃ D : Derivation k (FractionRing (L ⊗[k] K)) (FractionRing (L ⊗[k] K)),
      (∀ c : L, D (algebraMap (L ⊗[k] K) _ (c ⊗ₜ 1)) = algebraMap (L ⊗[k] K) _ (D₁ c ⊗ₜ 1)) ∧
      ∀ f : K, D (algebraMap (L ⊗[k] K) _ (1 ⊗ₜ f)) = algebraMap (L ⊗[k] K) _ (1 ⊗ₜ D₂ f)

end aux_sym_5167.aux_sym_9420
