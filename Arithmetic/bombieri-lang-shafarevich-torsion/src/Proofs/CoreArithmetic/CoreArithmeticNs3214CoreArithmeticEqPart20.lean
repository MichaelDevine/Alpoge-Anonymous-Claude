import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
import Proofs.ConvexMeasure.CoreArithmeticNs3034ContNormEq

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_21116 : IsTensorLiouvilleEqPred4 := by
  intro n F _ _ _ f y h
  let e := (Module.finBasis ℂ F).equivFunL
  obtain ⟨D, hD, o, m⟩ := eventually_nhds_iff.1 h
  have a : AnalyticAt ℂ (fun x j => e (f x) j) y := AnalyticAt.pi fun j => CoreArithmeticNs3034.analytic_prop_of_diff_on_diff_lem_6 (fun x => e (f x) j) D o
    (fun x k => (differentiableAt_pi.1 (e.differentiableAt.comp x (hD x k)) j).differentiableWithinAt) y m
  exact ((e.symm.toContinuousLinearMap.analyticAt _).comp a).congr (.of_forall fun x => e.symm_apply_apply (f x))

end ProjectiveVarieties.CoreArithmeticNs3214
