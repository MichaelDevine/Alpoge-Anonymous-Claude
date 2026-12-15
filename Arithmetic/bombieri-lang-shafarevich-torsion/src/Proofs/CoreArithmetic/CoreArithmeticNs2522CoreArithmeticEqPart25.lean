import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExists
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists
import Proofs.AbelianHeights.CoreArithmeticNs2522Computable24
import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart2

namespace CoreArithmeticNs2522

theorem core_arithmetic_eq_lem_20468 (h : IsComputableEqPred) : IsCoreArithmeticLePred62 := by
  refine ⟨fun _ => core_arithmetic_exists_lem_1310, fun ⟨e, C, matrix_linear_dvd_of_ideal_prime_lem⟩ => ?_, fun ⟨e, C, he, hC, matrix_linear_dvd_of_ideal_prime_lem⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C matrix_linear_dvd_of_ideal_prime_lem).1
    obtain ⟨D, -, p⟩ := abelian_heights_eq_lem_1450
    exact ⟨core_arithmetic_eq_lem_22790 abelian_heights_exists_lem_2 t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, witt_subspace_eq_lem_118.1 (core_arithmetic_eq_lem_22790 abelian_heights_exists_lem_2 t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C matrix_linear_dvd_of_ideal_prime_lem).2 he hC
    exact ⟨core_arithmetic_prop_of_computable_lem_14 abelian_heights_exists_lem_2 t hM hC', witt_subspace_eq_lem_118.2.1 (core_arithmetic_prop_of_computable_lem_14 abelian_heights_exists_lem_2 t hM hC'),
      witt_subspace_eq_lem_118.2.2 M C' abelian_heights_eq_lem_1450 hM hC' t⟩

end CoreArithmeticNs2522
