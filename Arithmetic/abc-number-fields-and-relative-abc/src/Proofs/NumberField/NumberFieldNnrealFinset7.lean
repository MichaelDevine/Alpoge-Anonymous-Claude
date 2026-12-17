import Proofs.NumberField.NumberFieldZmodDist2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

def AuxNs1164 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4),
      (∀ v, s ≠ N v) →
    A.AuxNs1526 (C.aux_sym_347 s) ∧ aux_sym_10033.AuxNs2652 (C.aux_sym_347 s) (k * R)

def AuxNs3749 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (p : A.F × A.F), E.aux_sym_10349 p →
    A.D (E.aux_sym_347 p) = -∑ j ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_377 ((E.aux_decl_973 (j + 1)).map (aux_sym_8762 p (j + 1)))

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
