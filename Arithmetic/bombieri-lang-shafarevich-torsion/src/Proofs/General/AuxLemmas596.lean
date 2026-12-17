import Proofs.WittVector.WittMvpolyPrime
import Proofs.Finset.FinsetCardFinsuppEq
import Proofs.WittVector.WittMvpolySubmoduleLt
import Proofs.WittVector.WittMvpolyPrimeMem2
import Proofs.WittVector.WittMvpolySubmoduleLe7

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_15445 (diagonal : primeFinsuppSumDef) (quotient : wittPrimeCoeffDef_15)
    (monomial : auxDef_2151) (aux_sym_1628 : auxDef_6437) : wittSubmodulePrimeDef_2 :=
  aux_sym_1628 diagonal (monomial quotient)

theorem aux_lem_17493 : wittSubmodulePrimeDef_2 :=
  aux_lem_15445 aux_lem_9363 aux_lem_18536 aux_lem_17069 aux_lem_9415

end aux_sym_5167.AuxNs1036
