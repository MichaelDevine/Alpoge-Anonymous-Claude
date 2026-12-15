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

private theorem cont_eq_lem_252 (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → EuclideanPlaneR2) :
    Continuous fun q => F.val (core_arithmetic_eq_lem_4396 S (coreArithmeticDef_2770 q y)) :=
  continuousOn_univ.1 ((convex_eq_lem_6 F S y).continuousOn isOpen_univ)

private theorem core_arithmetic_mem_lem_8 (o b : EuclideanPlaneR2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem log_card_le_lem_74 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : ConvexMeasureNs1152 G T u c) (y : V → EuclideanPlaneR2) (b : EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 T y) + (F.g (coreArithmeticDef_2770 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) := by
  have key := core_arithmetic_le_of_cont_lem
    (𝔲 := fun r => F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (coreArithmeticDef_2770 (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((cont_eq_lem_252 F _ y).comp AffineMap.lineMap_continuous)
    ((((cont_eq_lem_252 F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := matrix_linear_eq_lem_192 F hG h0
        (core_arithmetic_mem_lem_8 (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (core_arithmetic_mem_lem_8 (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (coreArithmeticDef_2770 (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.tensor_liouville_eq_lem_158 hr] at key
  linarith [convex_measure_le_lem_608 T u c F.toLogPlacedTensorCost y]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
