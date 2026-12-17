import Proofs.NumberField.NumberFieldZmodDist
import Proofs.Measure.MeasureEventuallyFilter12

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def finsetSumDef_89 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (e + 1)) (E.aux_decl_973 (e + 1))).toReal

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
