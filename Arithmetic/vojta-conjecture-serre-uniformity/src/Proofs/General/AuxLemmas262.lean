import Proofs.General.AuxLemmas567
import Proofs.WittVector.WittMvpolyRingHom15
import Proofs.WittVector.WittMvpolyRingHom18
import Proofs.WittVector.WittMvpolyRingHom21
import Proofs.MvPolynomial.MvpolyPrimeEval

namespace aux_sym_5167.aux_sym_10058.AuxStruct12

theorem aux_lem_20733 : AuxNs4345 := of_prime_lem_6 AuxNs4269.aux_lem_21277 AuxNs4269.aux_lem_23096 AuxNs4269.aux_lem_22198
  fun d n M p _ hp => aux_sym_10514.prime_eq_zero_lem d n M p hp _

open aux_sym_4249.AuxNs4096.aux_sym_9450 in
theorem aux_lem_32430 : mvpolyPrimeFinsetDef fun d n M => min (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_10514.aux_sym_5025 d n M) := by
  refine of_prime_lem_6 AuxNs4269.aux_lem_21277 AuxNs4269.aux_lem_23096 AuxNs4269.aux_lem_22198 fun d n M p _ => ?_
  rcases le_total (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_10514.aux_sym_5025 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => aux_sym_9444.aux_lem_27927 d n M p hp _ θ Q hθ
      (aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => aux_sym_10514.prime_eq_zero_lem d n M p hp _

end aux_sym_5167.aux_sym_10058.AuxStruct12
