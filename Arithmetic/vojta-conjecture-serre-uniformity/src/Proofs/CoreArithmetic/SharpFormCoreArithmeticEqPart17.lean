import Proofs.CoreArithmetic.PointBoundsCoreArithmeticEqPart3
import Proofs.AbelianHeights.SharpFormLogHeightFinrankPart2
import Proofs.CoreArithmetic.SharpFormWittSubspaceLe
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart5

namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
open AbcStatement (tower)

theorem core_arithmetic_eq_lem_21350 : IsArtinGaloisEqPred808 :=
  have k := core_arithmetic_eq_lem_10670
  have transfer := witt_subspace_eq_lem_986 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.mvpolyPolyDef_636
  core_arithmetic_eq_lem_12062 k.card_le_lem_860 k.dual core_arithmetic_eq_lem_14920.reg schemes_curves_eq_lem_1550 (k.val_fld_3284 matrix_linear_ne_zero_lem_526)
    (polynomial_rings_eq_lem_5986 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.dependent) combinatorics_graph_eq_lem_5172 (polynomial_rings_le_lem_1414 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.linear)
    (core_arithmetic_eq_lem_10016 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg transfer) (witt_subspace_le_lem_1282 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.linear transfer)
    (abelian_heights_lt_lem_20 k.card_le_lem_860 core_arithmetic_eq_lem_17088.core_arithmetic_eq_lem_16344 core_arithmetic_eq_lem_17088.bounded core_arithmetic_eq_lem_17088.root core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.dependent transfer)
    (abelian_heights_eq_lem_2066 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.linear core_arithmetic_eq_lem_14920.dependent)

theorem core_arithmetic_eq_lem_13606 : IsLogEqPred8 := by
  have root : EffectiveForm.Lang.AbelianHeightsNs158 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] := core_arithmetic_eq_lem_17088.root 0 _ _ ⟨(core_arithmetic_eq_lem_17088.core_arithmetic_eq_lem_16344 0).1, fun _ => le_rfl⟩
  have frames := PointBounds.core_arithmetic_eq_lem_7970
  unfold PointBounds.IsWittSubspaceEqPred1382 at frames
  have h := core_arithmetic_eq_lem_21350 _ _ (log_eq_lem_164 core_arithmetic_eq_lem_17088.bounded root frames)
  beta_reduce at h
  unfold IsLogEqPred8 polynomialRingsDef_964
  exact log_eq_lem_174 (X := fun g j => tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] g (artinGaloisDef_780 g j) + 1) ^ 5))
    (Z := fun g _ => tower 3 (sumDef_256 g 3)) (T := fun g _ => tower 4 (sumDef_256 g 4)) h

theorem core_arithmetic_eq_lem_8434 : CoreArithmeticStruct210 :=
  have atlas := schemes_curves_eq_lem_3776 artin_galois_eq_lem_9918 schemes_curves_eq_lem_668 schemes_curves_eq_lem_132
    (schemes_curves_eq_lem_2096 schemes_curves_eq_lem_132)
  have poly := abs_eq_lem_1114 core_arithmetic_eq_lem_14218
  core_arithmetic_prop_of_log_lem_40 core_arithmetic_eq_lem_14218 atlas
    (core_arithmetic_eq_lem_9320 (artin_galois_eq_lem_9092 polynomial_rings_eq_lem_5108 val_le_lem_260) atlas core_arithmetic_eq_lem_10670.dual
      scheme_mem_lem_2) core_arithmetic_eq_lem_10670.dual schemes_curves_eq_lem_2596 matrix_linear_eq_lem_948 poly
    (core_arithmetic_exists_lem_432 core_arithmetic_eq_lem_14218 poly schemes_curves_eq_lem_3838) schemes_curves_eq_lem_1298 core_arithmetic_eq_lem_7868.2
    (c := fun g => polynomialRingsDef_964 g g) core_arithmetic_eq_lem_13606.core_arithmetic_eq_lem_10550

theorem core_arithmetic_eq_lem_16068 : CoreArithmeticStruct426 :=
  core_arithmetic_prop_lem_104 (core_arithmetic_eq_lem_21290 core_arithmetic_eq_lem_14218) schemes_curves_eq_lem_1298
    (witt_subspace_eq_lem_1620 core_arithmetic_eq_lem_14218) core_arithmetic_eq_lem_8434

end Arithmetic2.V.SharpForm
