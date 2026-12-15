module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticEq
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.CoreArithmetic.CoreArithmeticNs3422CoreArithmeticLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 CoreArithmeticNs3422
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
private theorem abs_exists_lem_286 (x : S.X) : {r | ∃ y, S.CoreArithmeticNs42 y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.prime_eq_lem_232 x, rfl⟩
private theorem abs_exists_lem_492 (x : S.X) : ∀ r ∈ {r | ∃ y, S.CoreArithmeticNs42 y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (ConvexMeasureNs1540.tendsto_le_lem_56 h.1).2

theorem convex_measure_exists_lem_336 {x : S.X} {y} (h : S.CoreArithmeticNs42 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.abs_exists_lem_492 x⟩ ⟨y, h, rfl⟩
theorem convex_measure_exists_lem_158 (x : S.X) : ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := core_arithmetic_exists_lem_934 (S.prime_eq_lem_232 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.abs_exists_lem_286 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.convex_measure_exists_lem_336 rep)⟩
theorem convex_measure_exists_lem_448 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.core_arithmetic_eq_lem_244 a) :
    ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, le, convexMeasureDef_462⟩ := core_arithmetic_exists_lem_240 rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (CoreArithmeticNs1618.core_arithmetic_eq_lem_6424 (fun i => by positivity) ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', coeff_deg_le_of_mvpoly_poly_lem, (le.trans_eq least).antisymm (S.convex_measure_exists_lem_336 coeff_deg_le_of_mvpoly_poly_lem), convexMeasureDef_462⟩
theorem convex_measure_eq_zero_lem_348 (x : S.X) : 0 ≤ S.D x := le_csInf (S.abs_exists_lem_286 x) (S.abs_exists_lem_492 x)
private theorem convex_measure_le_lem_2052 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, le, -⟩ := rep.smul t
  exact (S.convex_measure_exists_lem_336 (x := t • x) coeff_deg_le_of_mvpoly_poly_lem).trans (least ▸ le)
theorem convex_measure_eq_lem_1554 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.convex_measure_le_lem_2052 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.convex_measure_eq_zero_lem_348 _
  · have back := S.convex_measure_le_lem_2052 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem convex_measure_le_lem_3374 (g : ProjectiveVarieties) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 x
  exact (S.convex_measure_exists_lem_336 (x := g • x) (rep.matrix_linear_eq_lem_120 g).1).trans_eq ((rep.matrix_linear_eq_lem_120 g).2.trans least)
theorem convex_measure_le_lem_400 (g : ProjectiveVarieties) (x : S.X) : S.D (g • x) = S.D x :=
  (S.convex_measure_le_lem_3374 g x).antisymm (by simpa only [inv_smul_smul] using S.convex_measure_le_lem_3374 g⁻¹ (g • x))
theorem convex_measure_le_lem_1824 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, h_step_hyp_47784⟩ := S.convex_measure_exists_lem_158 z
  exact (S.convex_measure_exists_lem_336 (x := x ⊞ z) (rep.box coeff_deg_le_of_mvpoly_poly_lem).1).trans (least ▸ h_step_hyp_47784 ▸ (rep.box coeff_deg_le_of_mvpoly_poly_lem).2)
theorem convex_measure_eq_lem_3980 : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := core_arithmetic_exists_lem_934 (S.prime_eq_lem_232 x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.convex_measure_exists_lem_336 rep).trans le
theorem convex_measure_le_lem_470 (a : ℝ≥0) (x : S.X) : S.D (S.convex_measure_le_lem_8 a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨y', coeff_deg_le_of_mvpoly_poly_lem, le, -⟩ := rep.convex_measure_le_lem_8 a
  exact (S.convex_measure_exists_lem_336 (x := S.convex_measure_le_lem_8 a x) coeff_deg_le_of_mvpoly_poly_lem).trans (le.trans_eq least)
theorem convex_measure_le_lem_1958 (a : ℝ≥0) (x : S.X) : norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a x) ≤ norm_integral_eq_of_measurable_lem x := by
  have short := (core_arithmetic_eventually_lem_36 S a).dist_le_mul x.1 0
  rwa [core_arithmetic_eq_lem_9316 combinatorics_graph_eventually_lem_28 (.of_forall fun _ => CoreArithmeticNs1618.abs_eq_zero_lem_132 _), NNReal.coe_one, one_mul] at short
theorem tendsto_eq_lem_298 (x : S.X) : Tendsto (fun a => S.convex_measure_le_lem_8 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (core_arithmetic_eventually_lem_36 S a').dist_le_mul x.1 x'
  rw [core_arithmetic_eq_lem_22722 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.convexMeasureDef_188 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.convexMeasureDef_188 a' x.1) x.1 x']
theorem convex_measure_eq_lem_4594 : Dense (⋃ a, S.core_arithmetic_eq_lem_244 a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_eq_lem_298 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.convex_measure_mem_lem_234 a x.1 x.2⟩)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
