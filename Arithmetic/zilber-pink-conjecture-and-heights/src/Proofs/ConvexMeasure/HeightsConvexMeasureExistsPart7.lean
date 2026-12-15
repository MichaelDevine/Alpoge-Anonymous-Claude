module
public import Proofs.ConvexMeasure.HeightsCoreArithmeticEqPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.TensorLiouville.CoreArithmeticNs3422CoreArithmeticLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 CoreArithmeticNs3422
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem convex_measure_exists_lem_336 {x : S.X} {y} (h : S.CoreArithmeticNs42 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (ConvexMeasureNs1540.tendsto_le_lem_56 h'.1).2⟩ ⟨y, h, rfl⟩
theorem convex_measure_exists_lem_158 (x : S.X) : ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := core_arithmetic_exists_lem_934 (S.prime_eq_lem_232 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.CoreArithmeticNs42 y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.prime_eq_lem_232 x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.convex_measure_exists_lem_336 hy)⟩
theorem convex_measure_exists_lem_448 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.core_arithmetic_eq_lem_244 a) :
    ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.convex_measure_exists_lem_158 x
  have range := CoreArithmeticNs1618.core_arithmetic_eq_lem_6424 (fun i => by positivity)
    ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, convexMeasureDef_462⟩ := core_arithmetic_exists_lem_240 hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.convex_measure_exists_lem_336 hy'), convexMeasureDef_462⟩
theorem convex_measure_eq_zero_lem_348 (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.convex_measure_exists_lem_158 x
  exact hD ▸ (ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).2
private theorem convex_measure_le_lem_2052 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', hy', le, -⟩ := CoreArithmeticNs42.smul hy t
  exact (S.convex_measure_exists_lem_336 (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem convex_measure_eq_lem_1554 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.convex_measure_le_lem_2052 t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.convex_measure_eq_zero_lem_348 (0 • x)
  · have back := S.convex_measure_le_lem_2052 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem convex_measure_le_lem_3374 (g : ProjectiveVarieties) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨hy', e⟩ := CoreArithmeticNs42.matrix_linear_eq_lem_120 hy g
  exact (S.convex_measure_exists_lem_336 (x := g • x) hy').trans (e.trans hD).le
theorem convex_measure_le_lem_400 (g : ProjectiveVarieties) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.convex_measure_le_lem_3374 g x) (by simpa using S.convex_measure_le_lem_3374 g⁻¹ (g • x))
theorem convex_measure_le_lem_1824 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', hy', hD'⟩ := S.convex_measure_exists_lem_158 z
  obtain ⟨h, le⟩ := CoreArithmeticNs42.box hy hy'
  exact (S.convex_measure_exists_lem_336 (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem convex_measure_eq_lem_3980 : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := core_arithmetic_exists_lem_934 (S.prime_eq_lem_232 x) (c := c) fun ε hε => by
    obtain ⟨x', hx', sum_ne_zero_of_abs_lem⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.convex_measure_exists_lem_158 x'
    exact ⟨x'.1, x'.2, y', hy', sum_ne_zero_of_abs_lem, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.convex_measure_exists_lem_336 hy).trans le
theorem convex_measure_le_lem_470 (a : ℝ≥0) (x : S.X) : S.D (S.convex_measure_le_lem_8 a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', hy', le, -⟩ := CoreArithmeticNs42.convex_measure_le_lem_8 hy a
  exact (S.convex_measure_exists_lem_336 (x := S.convex_measure_le_lem_8 a x) hy').trans (le.trans hD.le)
theorem convex_measure_le_lem_1958 (a : ℝ≥0) (x : S.X) : norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a x) ≤ norm_integral_eq_of_measurable_lem x := by
  have fix : S.convexMeasureDef_188 a 0 = 0 :=
    core_arithmetic_eq_lem_9316 (combinatorics_graph_eventually_lem_28 (S := S)) (.of_forall fun _ => CoreArithmeticNs1618.abs_eq_zero_lem_132 _)
  have short := (core_arithmetic_eventually_lem_36 S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem tendsto_eq_lem_298 (x : S.X) : Tendsto (fun a => S.convex_measure_le_lem_8 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', sum_ne_zero_of_abs_lem⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (core_arithmetic_eventually_lem_36 S a').dist_le_mul x.1 x'
  rw [core_arithmetic_eq_lem_22722 ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt sum_ne_zero_of_abs_lem) (dist_comm x.1 x' ▸ sum_ne_zero_of_abs_lem)).trans_eq (add_halves ε))
theorem convex_measure_eq_lem_4594 : Dense (⋃ a, S.core_arithmetic_eq_lem_244 a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_eq_lem_298 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.convex_measure_mem_lem_234 a x.1 x.2⟩)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
