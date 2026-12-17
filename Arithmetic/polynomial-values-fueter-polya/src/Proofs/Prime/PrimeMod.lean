module
public import Proofs.Prime.PrimeMod6
public import Proofs.WittVector.WittMvpolySubmoduleEq4
public import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq
public import Proofs.WittVector.WittPrimeCoeffIff
public import Proofs.MvPolynomial.MvpolySubmodulePrime4
public import Proofs.WittVector.WittMvpolySubmodule13
public import Proofs.WittVector.WittMvpolySubmodule15
public import Proofs.MvPolynomial.MvpolyFinrankSubmodule2

@[expose] public section

namespace aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.AuxNs5246

theorem of_prime_lem_60
    (aux_sym_1567 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2379 p K)
    (family : AuxNs272.wittMvpolyIdealDef_6) : auxDef_4106 :=
  aux_lem_23261 (fun p _ => prime_lem_4 p _ (aux_sym_1567 p _) (prime_lem_18 p _ aux_decl_911)
    (prime_lem_25 p _ (aux_decl_661 p) aux_decl_911) (prime_lem_12 p _ (aux_decl_661 p) aux_decl_911) (aux_lem_23954 _)) family

end aux_sym_5167.V.aux_sym_286
