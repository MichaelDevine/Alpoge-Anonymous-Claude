import Proofs.CoreArithmetic.SchemesCurvesNs522NatDegExists
import Proofs.WittSubspace.SchemesCurvesNs522CoreArithmetic28
import Proofs.CoreArithmetic.SchemesCurvesNs522AbelianHeightsLe
import Proofs.CoreArithmetic.SchemesCurvesNs522CoreArithmeticEq
import Proofs.SchemesCurves.SchemesCurvesNs522Lift
import Proofs.SchemesCurves.SchemesCurvesNs522LogEventually30
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs522WittSubspace676
import Proofs.SchemesCurves.SchemesCurvesNs522ConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs522AbelianHeightsEq
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesEqPart3
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesEqPart4
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesEqPart5
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs522Matrix10
import Proofs.SchemesCurves.SchemesCurvesNs522SchemesCurvesEqPart6
import Proofs.SchemesCurves.SchemesCurvesNs522TensorLiouville6
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsEq
import Proofs.SchemesCurves.SchemesCurvesNs522LogEventually30Part2
import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEq
import Proofs.SchemesCurves.SchemesCurvesNs522StatementTypeBridge

namespace Arithmetic2.CoreArithmeticNs50
open SchemesCurvesNs522

theorem core_arithmetic_eq_lem_8318 (h : CoreArithmeticStruct424) : SmoothCurve.IsCoreArithmeticExistsPred12 :=
  have h0 : SchemesCurvesStruct206 := ⟨h⟩
  have h1 : SchemesCurvesStruct130 := ⟨h0, core_arithmetic_eq_lem_22894 h0⟩
  have h2 : SchemesCurvesStruct290 := ⟨h1, witt_subspace_lt_lem_190 h1⟩
  have h3 : SchemesCurvesStruct276 := ⟨h2, core_arithmetic_eq_lem_17592 h2⟩
  have h4 : SchemesCurvesStruct90 := ⟨h3, core_arithmetic_eq_lem_20670 h3⟩
  have h5 : SchemesCurvesStruct18 := ⟨h4, schemes_curves_exists_lem_22 h4⟩
  have core_arithmetic_eq_lem_23628 : SchemesCurvesStruct34 := ⟨h5, sum_prod_eq_lem_152 h5⟩
  have h7 : SchemesCurvesStruct10 := ⟨core_arithmetic_eq_lem_23628, schemes_curves_eq_lem_382 core_arithmetic_eq_lem_23628⟩
  have h_dvd_hyp_98 : SchemesCurvesStruct144 := ⟨h7, core_arithmetic_eq_lem_10402 h7⟩
  have h_eq_hyp_32 : WittSubspaceStruct58 := ⟨h_dvd_hyp_98, schemes_curves_prop_of_scheme_lem_234 h_dvd_hyp_98⟩
  have h_step_hyp_48100 : SchemesCurvesStruct52 := ⟨h_eq_hyp_32, abelian_heights_eq_lem_896 h_eq_hyp_32⟩
  have h_step_hyp_13094 : SchemesCurvesStruct84 := ⟨h_step_hyp_48100, schemes_curves_eq_lem_3768 h_step_hyp_48100⟩
  have h12 : SchemesCurvesStruct132 := ⟨h_step_hyp_13094, schemes_curves_exists_lem_182 h_step_hyp_13094⟩
  have h13 : SchemesCurvesStruct76 := ⟨h12, schemes_curves_eq_lem_3820 h12⟩
  have h_step_hyp_27294 : SchemesCurvesStruct64 := ⟨h13, schemes_curves_eq_lem_3828 h13⟩
  have h_norm_lt_hyp_10 : SchemesCurvesStruct74 := ⟨h_step_hyp_27294, schemes_curves_eq_lem_3000 h_step_hyp_27294⟩
  have h_norm_lt_hyp_22 : SchemesCurvesStruct212 := ⟨h_norm_lt_hyp_10, schemes_curves_eq_lem_2134 h_norm_lt_hyp_10⟩
  have h_le_hyp_4630 : WittSubspaceStruct76 := ⟨h_norm_lt_hyp_22, schemes_curves_eq_lem_3410 h_norm_lt_hyp_22⟩
  have h_step_hyp_41014 : SchemesCurvesStruct100 := ⟨h_le_hyp_4630, artin_galois_eq_lem_3792 h_le_hyp_4630⟩
  have h_eq_hyp_1574 : SchemesCurvesStruct184 := ⟨h_step_hyp_41014, schemes_curves_eq_lem_3810 h_step_hyp_41014⟩
  have h_le_hyp_11598 : SchemesCurvesStruct20 := ⟨h_eq_hyp_1574, schemes_curves_eq_lem_2650 h_eq_hyp_1574⟩
  have h21 : WittSubspaceStruct142 := ⟨h_le_hyp_11598, schemes_curves_eq_lem_2922 h_le_hyp_11598⟩
  polynomial_rings_eq_lem_1062 h21

end Arithmetic2.CoreArithmeticNs50
