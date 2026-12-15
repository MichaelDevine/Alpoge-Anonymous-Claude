module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.ConvexMeasure.ConvexMeasureNs2240ConvexMeasureLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace ConvexMeasureNs2058
variable (m : ConvexMeasureNs2058 CombinatoricsGraphNs16)
theorem convex_measure_exists_lem_234 : ∃ (J : MatrixStruct66 CombinatoricsGraphNs16) (Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16), m.ConvexMeasureNs94 J ∧ IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ := by
  refine ⟨_, _, ?_, ConvexMeasureNs2240.convex_measure_eq_lem_6120 m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (ConvexMeasureNs2240.convex_measure_eq_lem_4148 m).tendsto hs on

private theorem convex_measure_eq_lem_5504 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {w a b : X}
    (hn : norm_integral_eq_of_measurable_lem w ^ 2 = norm_integral_eq_of_measurable_lem (a ⊞₂ b) ^ 2) (hi : tensorLiouvilleDef_126 w a + tensorLiouvilleDef_126 w b = norm_integral_eq_of_measurable_lem (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  convex_measure_eq_lem_7478 ((pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 hn.le) hi.ge

private theorem convex_measure_mem_lem_428 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} {h_step_hyp_9558 ϱ : ℝ} (h0 : 0 ≤ h_step_hyp_9558)
    (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) (hc : ∀ ϱ, h_step_hyp_9558 ≤ ϱ → (x.lift ϱ I).Chain2 ∧ (x'.lift ϱ I).Chain2)
    (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (ϑ : ℝ) :
    convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift h_step_hyp_9558 I) (x'.lift h_step_hyp_9558 I) ϑ) - ϑ) := by
  have hf : ConvexMeasureNs2240.CoreArithmeticNs3494 h_step_hyp_9558 I (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [WittSubspaceNs1120.mvpoly_poly_eq_lem_28],
      fun t ht b => by cases b <;> simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, hc t ht]⟩
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [WittSubspaceNs1120.mvpoly_poly_eq_lem_28]⟩
  have le := ConvexMeasureNs2240.convex_measure_eq_lem_1888 m hf core_arithmetic_eq_lem_15176 (Set.mem_Ici.2 le_rfl) h_lt_hyp_82 h_lt_hyp_82
  simp only [ConvexMeasureNs2240.combinatorics_graph_eq_lem_2188] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.convex_measure_eq_of_prime_lem_54 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (hc ϱ h_lt_hyp_82).1 (hc ϱ h_lt_hyp_82).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem convex_measure_eq_of_disjoint_lem_8 {I I' : Finset CombinatoricsGraphNs16} {x y x' y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (artinGaloisDef_132 : x.Chain2) (ideal_norm_ideal_iff_lem : y.Chain2)
    (h_step_hyp_8732 : x'.Chain2) (h_step_hyp_27168 : y'.Chain2) (hx : x.ConvexMeasureNs1992 I) (hy : y.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I') (hy' : y'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16} {K : Finset CombinatoricsGraphNs16}, z.Chain2 → z.ConvexMeasureNs1992 K →
      ∀ a, (m.F z).step a ∈ {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F K) Unit S} :=
    fun c o a => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.Chain2 → (m.F z).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun c => (m.rep.integral_eq_lem_234 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 c).1
  rw [m.add I I' x x' artinGaloisDef_132 h_step_hyp_8732 hx hx' hd, m.add I I' y y' ideal_norm_ideal_iff_lem h_step_hyp_27168 hy hy' hd]
  exact ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) m.mass
    (w artinGaloisDef_132 hx) (w h_step_hyp_8732 hx')
    (w ideal_norm_ideal_iff_lem hy) (w h_step_hyp_27168 hy') ((mean artinGaloisDef_132).trans (mean ideal_norm_ideal_iff_lem).symm)

variable {m} {J : MatrixStruct66 CombinatoricsGraphNs16} {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : m.ConvexMeasureNs94 J) (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ)
  {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F} (r : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F)

include matrix_eq_zero_lem_168 h r
theorem ConvexMeasureNs94.tendsto_eq_lem_554 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨h_step_hyp_9558, h_step_hyp_61716⟩ := eventually_atTop.1
    ((hx.convex_measure_eq_lem_2282.and hx'.convex_measure_eq_lem_2282).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, h_step_hyp_9558 ≤ ϱ → (x.lift ϱ I).Chain2 ∧ (x'.lift ϱ I).Chain2 := fun ϱ h_lt_hyp_82 => (h_step_hyp_61716 ϱ h_lt_hyp_82).1
  have h0 : 0 ≤ h_step_hyp_9558 := (h_step_hyp_61716 h_step_hyp_9558 le_rfl).2
  have tendsto_norm_eq_lem_4 := fun ϱ (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) =>
    m.rep.abs_le_lem_16 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (hc ϱ h_lt_hyp_82).1 (hc ϱ h_lt_hyp_82).2
  have lim : ∀ {y y' : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.ConvexMeasureNs1992 I → y'.ConvexMeasureNs1992 I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 y y' ϑ))) :=
    fun hy hy' ϑ => (matrix_eq_zero_lem_168 (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 _ _ ϑ) I (ConvexMeasureNs2240.convex_measure_eq_lem_7456 ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (ConvexMeasureNs2240.abs_eq_lem_1536 hy hy' ϑ)).congr fun ϱ => by rw [← ConvexMeasureNs2240.combinatorics_graph_eq_lem_2188]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ + (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (tendsto_norm_eq_lem_4 h_step_hyp_9558 le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop h_step_hyp_9558] with ϱ h_lt_hyp_82 using (tendsto_norm_eq_lem_4 ϱ h_lt_hyp_82).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop h_step_hyp_9558] with ϱ h_lt_hyp_82
        refine Eventually.of_forall fun ϑ => ?_
        have a := convex_measure_mem_lem_428 m h0 hx hx' hc h_lt_hyp_82 ϑ
        have b := convex_measure_mem_lem_428 m h0 hx' hx (fun t ht => (hc t ht).symm) h_lt_hyp_82 ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.abs_le_lem_16 convex_measure_eq_lem_7592 h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop h_step_hyp_9558] with ϱ h_lt_hyp_82 using (tendsto_norm_eq_lem_4 ϱ h_lt_hyp_82).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem ConvexMeasureNs94.convex_measure_eq_lem_3520 (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.convex_measure_eq_lem_108, hx'.convex_measure_eq_lem_108]

omit matrix_eq_zero_lem_168 in
private theorem convex_measure_eq_lem_5112 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    tensorLiouvilleDef_126 (F x) (F x') = ConvexMeasureNs406.integralDef_18 I x x' := by
  have n : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 I → norm_integral_eq_of_measurable_lem (F z) ^ 2 = ConvexMeasureNs406.integralDef_18 I z z := fun hz => by
    rw [(r.integral_eq_lem_234 convex_measure_eq_lem_7592 h ⟨I, hz⟩).2, hz.combinatorics_graph_eq_lem]
  have e := abs_le_lem_16 (F x) (F x')
  rw [n hc.1, n hc.2.1, r.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1] at e
  linarith

private theorem ConvexMeasureNs94.convex_measure_eq_of_disjoint_lem_78 {I I' : Finset CombinatoricsGraphNs16} {x y x' y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I)
    (hy : y.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I') (hy' : y'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r hx hy).pow 2).add ((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.convex_measure_eq_lem_2282, hy.convex_measure_eq_lem_2282,
    hx'.convex_measure_eq_lem_2282, hy'.convex_measure_eq_lem_2282] with ϱ h0 c c' d d'
  rw [ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_26 hx hx' hd h0, ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_26 hy hy' hd h0]
  exact convex_measure_eq_of_disjoint_lem_8 m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem ConvexMeasureNs94.add (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).ConvexMeasureNs1992 I := ConvexMeasureNs406.combinatorics_graph_prop_lem_654
  have z' : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).ConvexMeasureNs1992 I' := ConvexMeasureNs406.combinatorics_graph_prop_lem_654
  have sq := fun {y y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hy : y.ConvexMeasureNs1992 I) (hy' : y'.ConvexMeasureNs1992 I') =>
    matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_78 h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_78 h r hx z z' hx' hd
  have polynomial_rings_eq_lem_4492 : ConvexMeasureNs406.mvpoly_poly_eq_lem_20.add x' = x' := by rw [ConvexMeasureNs406.add_comm', ConvexMeasureNs406.convex_measure_eq_lem_310]
  simp only [ConvexMeasureNs406.convex_measure_eq_lem_310, polynomial_rings_eq_lem_4492, r.zero, dist_self, ← norm_integral_eq_of_measurable_lem.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := abs_le_lem_16 (F (x.add x')) (F x)
  have e2 := abs_le_lem_16 (F (x.add x')) (F x')
  have matrix_linear_eq_lem_9940 := abs_le_lem_16 (F x) (F x')
  refine convex_measure_eq_lem_5504 ?_ ?_ <;> rw [convex_measure_le_lem_3988] <;> linarith

theorem ConvexMeasureNs94.lift (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) :
    F (x.lift ϱ I) = (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).ConvexMeasureNs1992 I := hx.lift ϱ.coe_nonneg
  have artinGaloisDef_1328 := hx.combinatorics_graph_prop_lem_1030 ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.combinatorics_graph_prop_lem_1030 ϱ.coe_nonneg le_rfl
  have c1 := hx.combinatorics_graph_prop_lem_1030 le_rfl le_rfl
  rw [hx.val_eq_zero_of_mvpoly_poly_lem] at c0 c1
  have hT : (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).ConvexMeasureNs1992 I := artinGaloisDef_1328.2.1.2.1
  have n : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 I → norm_integral_eq_of_measurable_lem (F z) ^ 2 = ConvexMeasureNs406.integralDef_18 I z z := fun hz => by
    rw [(r.integral_eq_lem_234 convex_measure_eq_lem_7592 h ⟨I, hz⟩).2, hz.combinatorics_graph_eq_lem]
  have n1 := n hL
  have polynomial_rings_not_lem_24 := n hT
  have convexMeasureDef_106 := n hx
  have core_arithmetic_le_lem_2850 := convex_measure_eq_lem_5112 h r artinGaloisDef_1328.2.1
  have core_arithmetic_le_lem_3670 := convex_measure_eq_lem_5112 h r c0.1
  have core_arithmetic_le_lem_5312 := convex_measure_eq_lem_5112 h r c1.2.1.symm
  have l1 := ConvexMeasureNs406.combinatorics_graph_eq_lem_6142 hx hL ϱ.coe_nonneg
  have sqrtNormIntegralDef := ConvexMeasureNs406.combinatorics_graph_eq_lem_6142 hx hT ϱ.coe_nonneg
  have core_arithmetic_le_lem_1308 := ConvexMeasureNs406.combinatorics_graph_eq_lem_6142 hx hx ϱ.coe_nonneg
  have linear_recurrence_eq_lem_486 := ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I (ConvexMeasureNs406.F (coreArithmeticDef_826 I)) (x.lift ϱ I)
  have linear_recurrence_eq_lem_500 := ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x (x.lift ϱ I)
  have linear_recurrence_eq_lem_320 := ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x (ConvexMeasureNs406.F (coreArithmeticDef_826 I))
  refine convex_measure_eq_lem_5504 ?_ ?_ <;>
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] <;> try rw [convex_measure_eq_lem_5064]
  · linear_combination n1 + l1 + (ϱ : ℝ) * linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 + (ϱ : ℝ) * sqrtNormIntegralDef + core_arithmetic_le_lem_1308 + (ϱ : ℝ) * linear_recurrence_eq_lem_320
      - (ϱ : ℝ) ^ 2 * polynomial_rings_not_lem_24 - convexMeasureDef_106 - 2 * (ϱ : ℝ) * core_arithmetic_le_lem_5312
  · linear_combination (ϱ : ℝ) * core_arithmetic_le_lem_2850 + core_arithmetic_le_lem_3670 + (ϱ : ℝ) * sqrtNormIntegralDef + core_arithmetic_le_lem_1308 + (ϱ : ℝ) * linear_recurrence_eq_lem_320
      - (ϱ : ℝ) ^ 2 * polynomial_rings_not_lem_24 - convexMeasureDef_106 - 2 * (ϱ : ℝ) * core_arithmetic_le_lem_5312
end ConvexMeasureNs2058

end PlacedTensorLiouville
