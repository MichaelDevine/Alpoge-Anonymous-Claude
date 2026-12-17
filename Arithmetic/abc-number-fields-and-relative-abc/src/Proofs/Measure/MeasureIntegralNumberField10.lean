import Proofs.NumberField.NumberFieldDistLog3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_3589 : Prop :=
  ∀ (A : AuxStruct6) (S S' : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 S' →
    A.aux_sym_377 S + A.aux_sym_377 S' + A.B.aux_decl_345 S S' - 4 ≤ A.aux_sym_377 (S ⊔ S') + A.aux_sym_377 (S ⊓ S')

def AuxNs3717 : Prop :=
  ∀ (A : AuxStruct6) (S S' : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.auxDef_9267 ℓ S S'

def auxDef_10929 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.AuxNs457 S → A.AuxNs457 S' →
    A.B.aux_sym_7820 q S n + A.B.aux_sym_7820 q S' n - A.B.auxDef_9267 q S S' ≤ A.B.aux_sym_7820 q (S ⊔ S') n + A.B.aux_sym_7820 q (S ⊓ S') n

def integralNnrealFinsetDef_4 : Prop :=
  ∀ (A : AuxStruct6) (y : A.M.F) (R : ℕ), aux_sym_10033.AuxNs2652 y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ =
      0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
