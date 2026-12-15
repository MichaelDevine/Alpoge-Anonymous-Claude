module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2722TendstoLogLePart2
import Proofs.ConvexMeasure.CoreArithmeticNs2722ConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2722LogCardLePart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem cont_eq_lem_252 (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → EuclideanPlaneR2) :
    Continuous fun q => F.val (core_arithmetic_eq_lem_4396 S (coreArithmeticDef_2770 q y)) :=
  continuousOn_univ.1 ((convex_eq_lem_6 F S y).continuousOn isOpen_univ)

private theorem core_arithmetic_mem_lem_8 (o b : EuclideanPlaneR2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem log_card_le_lem_74 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : ConvexMeasureNs1152 G T u c)
    (y : V → EuclideanPlaneR2) (b : EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 T y) + (F.g (coreArithmeticDef_2770 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) := by
  let pt : ℝ → EuclideanPlaneR2 := AffineMap.lineMap (y u) b
  have matrix_linear_exists_lem_288 : Continuous pt := AffineMap.lineMap_continuous
  have total := core_arithmetic_le_of_cont_lem (𝔲 := fun t => F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 (pt t) y)))
    (h := fun t => F.g (coreArithmeticDef_2770 (pt t) y) * Real.log (Fintype.card I)) ((cont_eq_lem_252 F _ y).comp matrix_linear_exists_lem_288)
    ((((cont_eq_lem_252 F _ y).comp matrix_linear_exists_lem_288).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine matrix_linear_eq_lem_192 F hG h0 (core_arithmetic_mem_lem_8 _ _ (by linarith) (by linarith) (by linarith))
        (core_arithmetic_mem_lem_8 _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (coreArithmeticDef_2770 (y u) y) = F.g y := F.tensor_liouville_eq_lem_158 <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have convex_measure_eq_lem_6218 := convex_measure_le_lem_608 T u c F.toLogPlacedTensorCost y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
