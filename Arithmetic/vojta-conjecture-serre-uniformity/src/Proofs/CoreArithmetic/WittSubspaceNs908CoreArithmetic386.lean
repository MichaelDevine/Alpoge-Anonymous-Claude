import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open Arithmetic2.E.WittSubspaceNs908 (WittSubspaceHomNs PrimeStruct134 PrimeStruct24 IsWittPrimeSuppEqZeroPred)

theorem core_arithmetic_prop_lem_386 (hH : WittSubspaceHomNs) (hΦ : PrimeStruct134) (hB : PrimeStruct24) (hW : IsWittPrimeSuppEqZeroPred) (h_step_hyp_37434 : WittSubspaceNs1182) (h_step_hyp_3308 : WittSubspaceNs1192)
    (hRT : IsWittSubspaceEqPred974) (h_step_hyp_50318 : MatrixLinearNs1528) (h_step_hyp_38600 : MvpolyPolyPrimeStruct38) (hN : WittSubspaceStruct250) (hC : IsWittSubspaceEqPred368) (hSc : WittTeichmullerPrimeStruct)
    (h_step_hyp_19804 : PrimeCoeffStruct) (h_le_hyp_4844 : PrimeCoeffStruct4) (hE : WittSubspaceNs1038) (h_step_hyp_29270 : MatrixLinearNs2436) : MvpolyPolyPrimeStruct8 :=
  h_step_hyp_29270 (hC hH hΦ (hRT hH hΦ hB hW h_step_hyp_37434 h_step_hyp_3308) h_step_hyp_50318 h_step_hyp_38600 hN) (hE hH hΦ hSc h_step_hyp_19804 h_le_hyp_4844)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
