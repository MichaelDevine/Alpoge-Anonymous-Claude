module
public import Proofs.CoreArithmetic.CoreCoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Core
open Arithmetic2

theorem core_arithmetic_prop_of_prime_lem_98 {constantSizeC : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC)
    (h_step_hyp_10650 : CardAbsStruct4) (h_step_hyp_26658 : IsCoreArithmeticEqPred2450) (h_step_hyp_47336 : IsCoreArithmeticEqPred2468)
    (h_step_hyp_15982 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.PolynomialRingsNs54) (hAlg : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.IsWittSubspaceEqPred1146) (h_step_hyp_32154 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.IsWittSubspaceEqPred1308)
    (h_step_hyp_56518 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.IsWittSubspaceEqPred1156) (h_step_hyp_44288 : IsCoreArithmeticEqPred1274)
    (h_step_hyp_36448 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceNs392 p K)
    (h_ne_zero_hyp_324 : IsPrimeEqPred46) (h_step_hyp_36746 : CoreArithmeticNs2750) : AbcStatement.IsCoreArithmeticExistsPred98 :=
  h_step_hyp_36746 (h_ne_zero_hyp_324 h_step_hyp_36448 (h_step_hyp_44288 (h_step_hyp_56518 h_step_hyp_15982 (h_step_hyp_32154 (core_arithmetic_eq_lem_12624 hM hC) (h_step_hyp_47336 (h_step_hyp_26658 h_step_hyp_10650)) h_step_hyp_15982 (hAlg h_step_hyp_15982)))))

end Arithmetic2.WittSubspaceWeightNs10.Core
