module

public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {S : Set (X × X)} {n n' x x' y z : X}

theorem core_arithmetic_le_lem_4096 (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ tensorLiouvilleDef_126 z n) (h₂ : 0 ≤ tensorLiouvilleDef_126 z n') : ConvexMeasureNs1122 n n' z :=
  le_antisymm (convex_measure_le_lem_3018 h z) (add_nonneg h₁ h₂)
theorem core_arithmetic_le_lem_5054 (h₁ : 0 ≤ tensorLiouvilleDef_126 z x) (h₂ : 0 ≤ tensorLiouvilleDef_126 z y) : 0 ≤ tensorLiouvilleDef_126 z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (convex_measure_le_lem_3684 z x y)

def ConvexMeasureNs1696 (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, ConvexMeasureNs1122 q.1 q.2 z
def CoreArithmeticNs2600 (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ ConvexMeasureNs1696 S x ∧ ConvexMeasureNs1696 S x' ∧ ∀ z, ConvexMeasureNs1696 S z → ConvexMeasureNs1122 x x' z}
structure CoreArithmeticNs498 (S : Set (X × X)) : Prop where
  matrix_linear_eq_lem_3368 : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  polynomial_rings_prop_lem_2038 : ∀ q ∈ S, ConvexMeasureNs1696 S q.1 ∧ ConvexMeasureNs1696 S q.2

theorem CoreArithmeticNs2600.abs_le_lem_984 (hx : x ∈ CoreArithmeticNs2600 S) : ConvexMeasureNs1696 S x := hx.choose_spec.2.1
theorem CoreArithmeticNs2600.convex_measure_le_lem_3684 (hx : x ∈ CoreArithmeticNs2600 S) (hy : ConvexMeasureNs1696 S y) (hz : ConvexMeasureNs1696 S z) : tensorLiouvilleDef_126 z (x ⊞₂ y) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [convex_measure_eq_lem_5090, ConvexMeasureNs1122.convex_measure_le_lem_3684 o (k y hy) (k z hz), add_comm]
theorem CoreArithmeticNs2600.convex_measure_eq_lem_18 (hx : x ∈ CoreArithmeticNs2600 S) (hy : ConvexMeasureNs1696 S y) (hz : ConvexMeasureNs1696 S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [convex_measure_eq_lem_5090 x (y ⊞₂ z), convex_measure_eq_lem_5090 y z, ConvexMeasureNs1122.convex_measure_eq_lem_18 o (k z hz) (k y hy), convex_measure_eq_lem_5090 z, convex_measure_eq_lem_5090 x y]

namespace CoreArithmeticNs498
variable (h : CoreArithmeticNs498 S)
include h
theorem convex_measure_mem_lem_12 (hn : (n, n') ∈ S) : n ∈ CoreArithmeticNs2600 S :=
  ⟨n', h.matrix_linear_eq_lem_3368 _ hn, (h.polynomial_rings_prop_lem_2038 _ hn).1, (h.polynomial_rings_prop_lem_2038 _ hn).2, fun _ hz => hz _ hn⟩
theorem core_arithmetic_eq_lem_23386 (hx : ConvexMeasureNs1696 S x) (hy : ConvexMeasureNs1696 S y) : ConvexMeasureNs1696 S (x ⊞₂ y) :=
  fun q hq => ConvexMeasureNs1122.box (h.matrix_linear_eq_lem_3368 q hq) (hx q hq) (hy q hq)
theorem core_arithmetic_prop_lem_440 : CoreArithmeticNs488 (CoreArithmeticNs2600 S) where
  zero := ⟨0, convex_measure_eq_lem_2852 0, fun q _ => convex_measure_eq_zero_lem_1000 _ _, fun q _ => convex_measure_eq_zero_lem_1000 _ _, fun z _ => by simp [ConvexMeasureNs1122]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', convex_measure_eq_zero_lem_706 o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).abs_eq_lem_10 a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', h_step_hyp_62362, matrix_linear_eventually_of_submodule_lem_4, ky', ideal_norm_ideal_iff_lem⟩ =>
    have sum := convex_measure_eq_zero_lem_826 h_step_hyp_62362 o (ideal_norm_ideal_iff_lem x k) (ideal_norm_ideal_iff_lem x' k')
    ⟨x' ⊞₂ y', sum.1, h.core_arithmetic_eq_lem_23386 k matrix_linear_eventually_of_submodule_lem_4, h.core_arithmetic_eq_lem_23386 k' ky', fun z hz => sum.2 z (ideal_norm_ideal_iff_lem z hz) (c z hz)⟩
  add _ hx _ hy _ hz := CoreArithmeticNs2600.convex_measure_le_lem_3684 hx (CoreArithmeticNs2600.abs_le_lem_984 hy) (CoreArithmeticNs2600.abs_le_lem_984 hz)
theorem abs_eq_zero_lem_356 (hz : ConvexMeasureNs1696 S z) : MatrixLinearNs370.ConvexMeasureConeNs22 {x | x ∈ CoreArithmeticNs2600 S ∧ tensorLiouvilleDef_126 z x = 0} where
  zero := ⟨h.core_arithmetic_prop_lem_440.zero, convex_measure_eq_zero_lem_128 z⟩
  smul a x hx := ⟨h.core_arithmetic_prop_lem_440.smul a x hx.1, by rw [convex_measure_eq_lem_5064, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.core_arithmetic_prop_lem_440.box x hx.1 y hy.1, by
    rw [CoreArithmeticNs2600.convex_measure_le_lem_3684 hx.1 (CoreArithmeticNs2600.abs_le_lem_984 hy.1) hz, hx.2, hy.2, add_zero]⟩
end CoreArithmeticNs498

end PlacedTensorLiouville.CoreArithmeticNs3666
