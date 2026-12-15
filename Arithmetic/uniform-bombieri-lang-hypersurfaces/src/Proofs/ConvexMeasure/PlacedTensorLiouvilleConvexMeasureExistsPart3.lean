module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.ConvexMeasure.ConvexMeasureNs2240ConvexMeasureLe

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
theorem convex_measure_exists_lem_234 : ∃ (J : MatrixStruct66 CombinatoricsGraphNs16) (Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16), m.ConvexMeasureNs94 J ∧ IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ :=
  ⟨_, _, fun _ _ => (ConvexMeasureNs2240.convex_measure_eq_lem_4148 m).tendsto, ConvexMeasureNs2240.convex_measure_eq_lem_6120 m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def matrixLinearDef_792 (f : MatrixStruct66 CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (ϑ : ℝ) : ℝ :=
  (f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) - ϑ) + (f (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x' x ϑ) - ϑ)

private theorem convex_measure_eq_of_disjoint_lem_78 {I I' : Finset CombinatoricsGraphNs16} {x y x' y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (artinGaloisDef_132 : x.Chain2) (ideal_norm_ideal_iff_lem : y.Chain2)
    (h_step_hyp_8732 : x'.Chain2) (h_step_hyp_27168 : y'.Chain2) (hx : x.ConvexMeasureNs1992 I) (hy : y.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I') (hy' : y'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : ConvexMeasureNs406 CombinatoricsGraphNs16} (hz : z.Chain2) => (m.rep.integral_eq_lem_234 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 hz).1
  rw [m.add I I' x x' artinGaloisDef_132 h_step_hyp_8732 hx hx' hd, m.add I I' y y' ideal_norm_ideal_iff_lem h_step_hyp_27168 hy hy' hd]
  exact ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) m.mass
    (fun a => .gen ⟨x, a, artinGaloisDef_132, hx, rfl⟩) (fun a => .gen ⟨x', a, h_step_hyp_8732, hx', rfl⟩) (fun a => .gen ⟨y, a, ideal_norm_ideal_iff_lem, hy, rfl⟩)
    (fun a => .gen ⟨y', a, h_step_hyp_27168, hy', rfl⟩) ((mean artinGaloisDef_132).trans (mean ideal_norm_ideal_iff_lem).symm)

private theorem convex_measure_mem_lem_428 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} {h_step_hyp_9558 ϱ : ℝ}
    (h : ConvexMeasureNs2240.CoreArithmeticNs3494 h_step_hyp_9558 I fun b : Bool => if b then x' else x) (h_lt_hyp_82 : h_step_hyp_9558 ≤ ϱ) (ϑ : ℝ) :
    convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift h_step_hyp_9558 I) (x'.lift h_step_hyp_9558 I) ϑ) - ϑ) := by
  have low := m.convex_measure_eq_lem_1852.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1090 _ (fun _ => true)
    (ConvexMeasureNs2240.convex_measure_eq_lem_7456 (h.chain ϱ h_lt_hyp_82 false) (h.chain ϱ h_lt_hyp_82 true) ϑ) fun _ _ => rfl
  have h_eq_hyp_5032 := ConvexMeasureNs2240.convex_measure_eq_lem_1888 m (s := WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici h_lt_hyp_82 h_lt_hyp_82
  simp only [ConvexMeasureNs2240.combinatorics_graph_eq_lem_2188] at h_eq_hyp_5032
  exact ⟨sub_nonneg.2 (by simpa [WittSubspaceNs1120.mvpoly_poly_eq_lem_28] using low), sub_le_sub_right h_eq_hyp_5032 ϑ⟩

variable {m} {J : MatrixStruct66 CombinatoricsGraphNs16} {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : m.ConvexMeasureNs94 J) (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ)
  {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F} (r : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F)

include matrix_eq_zero_lem_168 in
private theorem ConvexMeasureNs94.tendsto_eq_lem_482 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => convexMeasureDef_412 m.F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ))) := by
  simpa only [ConvexMeasureNs2240.combinatorics_graph_eq_lem_2188] using matrix_eq_zero_lem_168 _ I (ConvexMeasureNs2240.convex_measure_eq_lem_7456 ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (ConvexMeasureNs2240.abs_eq_lem_1536 hx hx' ϑ)

include matrix_eq_zero_lem_168 h r
theorem ConvexMeasureNs94.tendsto_eq_lem_554 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨h_step_hyp_9558, start⟩ := ConvexMeasureNs2240.convex_measure_exists_lem_96 (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : ConvexMeasureNs2240.CoreArithmeticNs3494 h_step_hyp_9558 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ h_lt_hyp_82 => by
      rintro (_ | _)
      exacts [start.chain ϱ h_lt_hyp_82 true, start.chain ϱ h_lt_hyp_82 false]⟩
  have formula := fun ϱ h_lt_hyp_82 =>
    m.rep.abs_le_lem_16 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (start.chain ϱ h_lt_hyp_82 false) (start.chain ϱ h_lt_hyp_82 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, matrixLinearDef_792 (convexMeasureDef_412 m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, matrixLinearDef_792 J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (matrixLinearDef_792 (convexMeasureDef_412 m.F) (x.lift h_step_hyp_9558 I) (x'.lift h_step_hyp_9558 I))
      ((eventually_ge_atTop h_step_hyp_9558).mono fun ϱ h_lt_hyp_82 => (formula ϱ h_lt_hyp_82).1.aestronglyMeasurable)
      ((eventually_ge_atTop h_step_hyp_9558).mono fun ϱ h_lt_hyp_82 => .of_forall fun ϑ => ?_) (formula h_step_hyp_9558 le_rfl).1
      (.of_forall fun ϑ => ((matrix_eq_zero_lem_168.tendsto_eq_lem_482 hx hx' ϑ).sub_const ϑ).add ((matrix_eq_zero_lem_168.tendsto_eq_lem_482 hx' hx ϑ).sub_const ϑ))
    have left := m.convex_measure_mem_lem_428 start h_lt_hyp_82 ϑ
    have right := m.convex_measure_mem_lem_428 start' h_lt_hyp_82 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, matrixLinearDef_792 J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.abs_le_lem_16 convex_measure_eq_lem_7592 h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop h_step_hyp_9558).mono fun ϱ h_lt_hyp_82 => ?_)
  exact (congrArg _ (formula ϱ h_lt_hyp_82).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem ConvexMeasureNs94.convex_measure_eq_lem_3520 (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.convex_measure_eq_lem_108, hx'.convex_measure_eq_lem_108] at lim
  exact tendsto_nhds_unique lim ((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem ConvexMeasureNs94.convex_measure_eq_of_disjoint_lem_78 {I I' : Finset CombinatoricsGraphNs16} {x y x' y' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hy : y.ConvexMeasureNs1992 I)
    (hx' : x'.ConvexMeasureNs1992 I') (hy' : y'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r hx hy).pow 2).add ((matrix_eq_zero_lem_168.tendsto_eq_lem_554 h r hx' hy').pow 2))
  filter_upwards [hx.convex_measure_eq_lem_2282, hy.convex_measure_eq_lem_2282, hx'.convex_measure_eq_lem_2282,
    hy'.convex_measure_eq_lem_2282, eventually_ge_atTop 0] with ϱ artinGaloisDef_132 ideal_norm_ideal_iff_lem h_step_hyp_8732 h_step_hyp_27168 h_lt_hyp_82
  rw [ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_26 hx hx' hd h_lt_hyp_82, ConvexMeasureNs406.convex_measure_eq_of_disjoint_lem_26 hy hy' hd h_lt_hyp_82]
  exact m.convex_measure_eq_of_disjoint_lem_78 artinGaloisDef_132 ideal_norm_ideal_iff_lem h_step_hyp_8732 h_step_hyp_27168 (hx.lift h_lt_hyp_82) (hy.lift h_lt_hyp_82) (hx'.lift h_lt_hyp_82) (hy'.lift h_lt_hyp_82) hd

private theorem ConvexMeasureNs94.convex_measure_eq_of_disjoint_lem_80 {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_78 h r hx (hx.tensorLiouvilleDef_6 (ξ := (2 : ℝ≥0)) (by norm_num)) hx' ConvexMeasureNs406.combinatorics_graph_prop_lem_654 hd
  have IsMatrixLePred24 := matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_78 h r hx ConvexMeasureNs406.combinatorics_graph_prop_lem_654 ConvexMeasureNs406.combinatorics_graph_prop_lem_654 hx' hd
  have convex_measure_eq_lem_4730 : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using CoreArithmeticNs3666.abs_eq_fld 1 2 (F x)
  rw [ConvexMeasureNs406.convex_measure_eq_lem_310, r.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 h ⟨I, hx⟩ two_ne_zero, convex_measure_eq_lem_4730, r.zero] at double
  rw [ConvexMeasureNs406.convex_measure_eq_lem_310, ConvexMeasureNs406.add_comm', ConvexMeasureNs406.convex_measure_eq_lem_310, r.zero, dist_comm 0] at IsMatrixLePred24
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans IsMatrixLePred24.symm)

theorem ConvexMeasureNs94.add (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  convex_measure_eq_lem_1448 (matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_80 h r hx hx' hd)
    (by rw [ConvexMeasureNs406.add_comm', matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_80 h r hx' hx hd.symm, dist_comm])

omit matrix_eq_zero_lem_168 in
private theorem convex_measure_eq_lem_5112 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    tensorLiouvilleDef_126 (F x) (F x') = ConvexMeasureNs406.integralDef_18 I x x' := by
  rw [tensorLiouvilleDef_126, (r.integral_eq_lem_234 convex_measure_eq_lem_7592 h ⟨I, hc.1⟩).2, (r.integral_eq_lem_234 convex_measure_eq_lem_7592 h ⟨I, hc.2.1⟩).2,
    r.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1, hc.1.combinatorics_graph_eq_lem, hc.2.1.combinatorics_graph_eq_lem]
  ring

theorem ConvexMeasureNs94.lift (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) :
    F (x.lift ϱ I) = (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ F x := by
  have top : (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).ConvexMeasureNs1992 I := ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl
  have up : (x.lift ϱ I).ConvexMeasureNs1992 I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.ConvexMeasureNs1992 I → norm_integral_eq_of_measurable_lem (F z) ^ 2 = ConvexMeasureNs406.integralDef_18 I z z := fun hz => by
    rw [(r.integral_eq_lem_234 convex_measure_eq_lem_7592 h ⟨I, hz⟩).2, hz.combinatorics_graph_eq_lem]
  have up_top := convex_measure_eq_lem_5112 h r (hx.combinatorics_graph_prop_lem_1030 ϱ.coe_nonneg le_rfl).2.1
  have h_eq_hyp_1680 := convex_measure_eq_lem_5112 h r (hx.combinatorics_graph_prop_lem_1030 ϱ.coe_nonneg le_rfl).1
  have h_eq_hyp_8306 := convex_measure_eq_lem_5112 h r (hx.combinatorics_graph_prop_lem_1030 le_rfl le_rfl).2.1
  rw [hx.val_eq_zero_of_mvpoly_poly_lem] at h_eq_hyp_1680 h_eq_hyp_8306
  have expand := fun {z : ConvexMeasureNs406 CombinatoricsGraphNs16} (hz : z.ConvexMeasureNs1992 I) => ConvexMeasureNs406.combinatorics_graph_eq_lem_6142 hx hz ϱ.coe_nonneg
  have self : norm_integral_eq_of_measurable_lem (F (x.lift ϱ I)) ^ 2 =
      tensorLiouvilleDef_126 (F (x.lift ϱ I)) (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) + tensorLiouvilleDef_126 (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, convex_measure_eq_lem_5064, up_top, h_eq_hyp_1680, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I _ (x.lift ϱ I),
      ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x]
  have box : norm_integral_eq_of_measurable_lem (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I)) ⊞₂ F x) ^ 2 = norm_integral_eq_of_measurable_lem (F (x.lift ϱ I)) ^ 2 := by
    rw [self, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, mul_pow, sq top, sq hx, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (F x), h_eq_hyp_8306, up_top,
      h_eq_hyp_1680, expand top, expand hx, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x (ConvexMeasureNs406.F _)]
    ring
  exact convex_measure_eq_lem_7478 ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 box).ge (box.trans self).le
end ConvexMeasureNs2058

end PlacedTensorLiouville
