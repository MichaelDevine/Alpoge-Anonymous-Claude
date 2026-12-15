import Proofs.CombinatoricsGraph.Subspace2Kappa41
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart7
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart9
import Proofs.WittSubspace.Subspace2FinPlaceEq
import Proofs.CoreArithmetic.Subspace2CoreArithmeticNePart2
import Proofs.WittSubspace.Subspace2WittSubspaceIff
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart3
import Proofs.WittSubspace.Subspace2DetCardLe

namespace Arithmetic2.Roth.Subspace2

noncomputable abbrev coreArithmeticDef_2436 := coreArithmeticDef_312 combinatoricsGraphDef_302 kappa34 (kappa33 kappa32) (kappa35 kappa34)
  (fun _ _ d => d) kappa36 coreArithmeticDef_1276

noncomputable abbrev coreArithmeticDef_1266 := kappa39 kappa41 kappa34 (kappa33 kappa32)
  (kappa35 kappa34) kappa36

theorem core_arithmetic_eq_lem_19576 : IsWittSubspaceEqPred998 (absDef_328 coreArithmeticDef_2436) := core_arithmetic_eq_lem_7650 combinatorics_graph_eq_lem_722
theorem core_arithmetic_eq_lem_18088 : IsWittSubspaceExistsPred258 := core_arithmetic_eq_lem_5418 combinatorics_graph_eq_lem_722
theorem core_arithmetic_eq_lem_15936 : IsComputableExistsPred := core_arithmetic_eq_lem_21018 combinatorics_graph_eq_lem_6252

theorem core_arithmetic_eq_lem_5644 : IsWittSubspaceEqPred742 (matrixLinearDef_884 coreArithmeticDef_2436) := core_arithmetic_prop_lem_3532 combinatorics_graph_eq_lem_722
theorem core_arithmetic_eq_lem_4876 : IsWittSubspaceExistsPred270 := core_arithmetic_eq_lem_22638 combinatorics_graph_eq_lem_722
theorem core_arithmetic_eq_lem_21186 : IsComputableExistsPred46 := core_arithmetic_eq_lem_16534 combinatorics_graph_eq_lem_6252

theorem core_arithmetic_eq_lem_9294 : IsWittSubspaceEqPred806 (coreArithmeticDef_1740 (absDef_328 coreArithmeticDef_2436)) := core_arithmetic_prop_lem_3114 combinatorics_graph_eq_lem_722
theorem core_arithmetic_eq_lem_5560 : IsWittSubspaceExistsPred174 := core_arithmetic_eq_lem_2792 combinatorics_graph_eq_lem_722
theorem core_arithmetic_eq_lem_17222 : IsFinPlaceComputableExistsPred := core_arithmetic_eq_lem_22266 combinatorics_graph_eq_lem_6252

theorem core_arithmetic_eq_lem_7974 : IsWittSubspaceEqPred934 (wittSubspaceDef_566 (kappa40 coreArithmeticDef_1266)) :=
  core_arithmetic_prop_lem_650 combinatorics_graph_eq_lem_4954 witt_subspace_ne_zero_lem_170 core_arithmetic_ne_zero_lem_540
theorem core_arithmetic_eq_lem_24882 : IsWittSubspaceExistsPred108 :=
  core_arithmetic_prop_lem_2828 combinatorics_graph_eq_lem_4954 witt_subspace_ne_zero_lem_170 core_arithmetic_ne_zero_lem_540
theorem core_arithmetic_eq_lem_23624 : IsComputableExistsPred214 :=
  core_arithmetic_prop_lem_1530 combinatorics_graph_eq_lem_6394 witt_subspace_ne_zero_lem_170 core_arithmetic_ne_zero_lem_540

theorem core_arithmetic_eq_lem_13788 : IsWittSubspaceEqPred1262 (wittSubspaceDef_700 (kappa40 coreArithmeticDef_1266)) :=
  core_arithmetic_prop_lem_3666 combinatorics_graph_eq_lem_4954 prod_ne_zero_lem_28
    core_arithmetic_eq_lem_9602
theorem core_arithmetic_eq_lem_7726 : IsWittSubspaceExistsPred56 :=
  core_arithmetic_prop_lem_1932 combinatorics_graph_eq_lem_4954 prod_ne_zero_lem_28
    core_arithmetic_eq_lem_9602
theorem exp_le_lem_12 : IsComputableExistsPred180 :=
  core_arithmetic_prop_lem_184 combinatorics_graph_eq_lem_6394 prod_ne_zero_lem_28
    core_arithmetic_eq_lem_9602

theorem exp_prop_lem_16 (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.IsAbsSumProdEqZeroPred (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40 coreArithmeticDef_1266 n 1 t)) :=
  exp_prop_lem_4 combinatorics_graph_eq_lem_4954 prod_ne_zero_lem_28
    core_arithmetic_eq_lem_9602 n t hn

theorem core_arithmetic_eq_lem_24218 : IsWittSubspaceEqPred1536 (coreArithmeticDef_2168 (kappa40 coreArithmeticDef_1266) IsFinPlaceLePred2) :=
  core_arithmetic_prop_lem_3758 combinatorics_graph_eq_lem_4954
theorem core_arithmetic_eq_lem_23192 : IsWittSubspaceExistsPred180 := core_arithmetic_eq_lem_19678 combinatorics_graph_eq_lem_4954
theorem core_arithmetic_eq_lem_11298 : IsComputableExistsPred78 := core_arithmetic_eq_lem_2298 combinatorics_graph_eq_lem_6394

theorem core_arithmetic_eq_lem_17160 : IsWittSubspaceLePred214 (coreArithmeticDef_148 (kappa40 coreArithmeticDef_1266)) :=
  core_arithmetic_prop_lem_2470 combinatorics_graph_eq_lem_4954
theorem core_arithmetic_eq_lem_792 : IsWittSubspaceExistsPred126 := core_arithmetic_eq_lem_11482 combinatorics_graph_eq_lem_4954
theorem core_arithmetic_eq_lem_11508 : IsComputableExistsPred104 := core_arithmetic_eq_lem_7646 combinatorics_graph_eq_lem_6394

theorem core_arithmetic_eq_lem_14702 : IsWittSubspaceEqPred1516 abelianHeightsDef_574 := witt_subspace_lt_lem_46
theorem core_arithmetic_eq_lem_706 : IsWittSubspaceExistsPred32 := fun n d => ⟨_, witt_subspace_lt_lem_46 n d⟩
theorem computable_eq_lem_374 : IsComputableExistsPred144 :=
  ⟨fun p => abelianHeightsDef_574 p.1 p.2,
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
        Computable.snd)).of_eq fun p => by simp only [abelianHeightsDef_574]; ring,
    witt_subspace_lt_lem_46⟩

theorem core_arithmetic_eq_lem_13790 : AbsStruct102 := core_arithmetic_eq_lem_18550 core_arithmetic_eq_lem_24882

theorem core_arithmetic_eq_lem_5732 : FinPlaceFinrankDisjointStruct (wittSubspaceDef_566 (kappa40 coreArithmeticDef_1266)) :=
  core_arithmetic_eq_lem_14912 _ core_arithmetic_eq_lem_7974

theorem core_arithmetic_eq_lem_3906 : IsPrimeAbsExistsPred12 (matrixDef_480 (wittSubspaceDef_700 (kappa40 coreArithmeticDef_1266))) :=
  core_arithmetic_eq_lem_10718 _ core_arithmetic_eq_lem_13788

theorem core_arithmetic_eq_lem_24366 : IsPrimeComputableExistsPred2 := core_arithmetic_eq_lem_5468 exp_le_lem_12

theorem core_arithmetic_eq_lem_7562 : MvpolyPolyMatrixStruct22 := core_arithmetic_eq_lem_4414 core_arithmetic_eq_lem_24882

end Arithmetic2.Roth.Subspace2
