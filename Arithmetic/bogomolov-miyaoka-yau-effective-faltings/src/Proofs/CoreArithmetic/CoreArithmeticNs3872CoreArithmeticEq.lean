import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open Arithmetic2.AllDegreesForm.CoreArithmeticNs134

theorem core_arithmetic_eq_lem_2756 (assemble : WittSubspaceNs522) (le : WittSubspaceNs916) (val_fld_3284 : WittSubspaceNs214) : IsPrimeNeZeroPred24 :=
  assemble le val_fld_3284

theorem core_arithmetic_prop_lem_1080 (assemble : CoreArithmeticNs2254) (core_arithmetic_eq_lem_17958 : IsPrimeEqPred134) (summable : CoreArithmeticNs2180)
    (h_step_hyp_30310 : CoreArithmeticNs2180 → IsLogPrimeSumLePred16) (sup : CoreArithmeticNs2180 → CoreArithmeticNs1270)
    (inf : IsPrimeEqPred134 → CoreArithmeticNs2180 → WittSubspaceNs770) (lower : CoreArithmeticNs2180 → WittSubspaceNs1124) (val_fld_3284 : WittSubspaceNs214) :
    IsPrimeNeZeroPred42 :=
  assemble (sup summable) (inf core_arithmetic_eq_lem_17958 summable) (lower summable) val_fld_3284 (h_step_hyp_30310 summable)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
