module
public import Proofs.CoreArithmetic.AnalyticZeroFreeWittSubspaceNs958
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExistsPred56
public import Proofs.ConvexMeasure.AnalyticZeroFreeSqrtCardSum
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart13
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureMeasurablePart5
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasurePrimePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeArtinGaloisGalois
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeArtinGaloisEqPart3
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart6
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe84
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumMem
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogSumIntegral
public import Proofs.ZetaLSeries.AnalyticZeroFreeMono

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem core_arithmetic_eq_lem_1002 (h_step_hyp_55878 : IsLogExistsPred56) (hI : WittSubspaceNs958) : RiemannHypothesis := by
  have h_step_hyp_52782 : IsLogSqrtExistsPred := convex_measure_eq_lem_3276 h_step_hyp_55878
  have h_eq_hyp_6304 : IsLogExpPrimeExistsPred := convex_measure_eq_lem_5080 h_step_hyp_52782
  have h_step_hyp_41114 : IsExpGaloisExistsPred := artin_galois_eq_lem_7394 (artin_galois_prop_of_galois_lem h_eq_hyp_6304)
  have h_step_hyp_53372 : IsLogGaloisExistsPred := artin_galois_eq_lem_1184 h_eq_hyp_6304 (convex_measure_prop_of_galois_lem h_step_hyp_52782) h_step_hyp_52782
  refine zeta_lseries_prop_lem_10 fun δ _ hδ => convex_measure_eq_lem_6704 (by linarith) ?_
  exact core_arithmetic_eq_lem_13904 (core_arithmetic_eq_lem_1070 hI) h_step_hyp_41114 h_step_hyp_53372 (artin_galois_prop_of_galois_lem_22 h_step_hyp_41114) (artin_galois_eq_of_galois_lem_2 h_step_hyp_41114) δ hδ

theorem core_arithmetic_eq_lem_22076 (hI : WittSubspaceNs958) : RiemannHypothesis :=
  core_arithmetic_eq_lem_1002 convex_measure_le_lem_1454 hI

end AnalyticZeroFree
