import Proofs.MvPolynomial.MvpolySubmodulePrime21

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def auxDef_1825 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → auxDef_10321 l M ≤ auxDef_10321 l' M') ∧
  ∀ l M, auxDef_10321 l M ≤ (8 * M + 8) ^ (3 ^ l)

end aux_sym_5167.aux_sym_10514
