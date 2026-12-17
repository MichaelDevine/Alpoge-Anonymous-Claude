import Proofs.NumberField.NumberFieldRingHomZmod2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_8580 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.normLogSumDef q a U U' ∧ A.B.normLogSumDef q a U U' ≤ aux_sym_4393 a * AuxStruct315.rel U U'

def auxDef_13875 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (a : A.AuxStruct4) (U U' h_step_3945 : A.M.Sub Unit), a ≠ 0 →
    A.B.normLogSumDef q a U h_step_3945 ≤ A.B.normLogSumDef q a U U' + A.B.normLogSumDef q a U' h_step_3945

def auxDef_14207 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.normLogSumDef q a (U ⊔ U') V ≤ A.B.normLogSumDef q a U V + A.B.normLogSumDef q a U' V + A.B.logDef_89 q U U' ∧
    A.B.normLogSumDef q a V (U ⊓ U') ≤ A.B.normLogSumDef q a V U + A.B.normLogSumDef q a V U' + A.B.logDef_89 q U U' ∧
    numberFieldFinrankNormDef_9 q a * AuxStruct315.rel U U' - A.B.normLogSumDef q a U U' ≤ A.B.logDef_89 q U U'

end aux_sym_5167.aux_sym_10058.AuxNs263
