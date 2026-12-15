module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart17
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction
public import Proofs.CombinatoricsGraph.MatrixLinearNs370AbsSumMem
import Proofs.CoreArithmetic.CoreArithmeticNs962CoreArithmeticIff
import all Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart2

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 CoreArithmeticNs962
variable {p : ℕ} [Fact p.Prime]

section Curves
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : Finset (OnePoint (AlgClosureLoc6 p))} {z z' : OnePoint (AlgClosureLoc6 p) → M.F}

theorem combinatorics_graph_prop_lem_636 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) (s) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (convexMeasureDef_844 p N z s) :=
  (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).1 (convex_measure_prop_lem_498 p N z s hn fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).2 (hk v core_arithmetic_eq_lem_15176))

theorem core_arithmetic_prop_of_zmod_lem_44 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v))
    (a : OnePoint (AlgClosureLoc6 p) → ℝ≥0) (s) :
    convexMeasureDef_844 p N (fun v => z v ⊞₂ a v • n) s = convexMeasureDef_844 p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  sum_mem_lem_820 p N z s hn (fun v core_arithmetic_eq_lem_15176 => (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hn _).2 (hk v core_arithmetic_eq_lem_15176)) a

theorem combinatorics_graph_eq_of_sum_lem_12 {P : Set M.F} (hP : ConvexMeasureConeNs22 P) {x : OnePoint (AlgClosureLoc6 p) → M.F}
    {φ : OnePoint (AlgClosureLoc6 p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, CombinatoricsGraphNs372 P (x v) (φ v)) {y : M.F}
    (hy : CombinatoricsGraphNs372 P y fun u => ∑ v ∈ N, φ v u) (s) : convexMeasureDef_844 p N (fun v => z v ⊞₂ x v) s = convexMeasureDef_844 p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, CombinatoricsGraphNs372 P y (fun u => ∑ v ∈ D, φ v u) ∧
      convexMeasureDef_844 p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = convexMeasureDef_844 p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, CombinatoricsGraphNs372.mvpoly_poly_eq_lem_20 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', matrix_linear_eq_lem_3368, par⟩ := (hx a).convex_measure_exists_lem_304
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v core_arithmetic_eq_lem_15176 => by
        split_ifs
        exacts [hP.box _ (hz v core_arithmetic_eq_lem_15176) _ (hx v).mem, hz v core_arithmetic_eq_lem_15176]
      have one := core_arithmetic_prop_of_zmod_lem_44 matrix_linear_eq_lem_3368 (fun v core_arithmetic_eq_lem_15176 => par _ (mem v core_arithmetic_eq_lem_15176)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (combinatorics_graph_prop_lem_636 matrix_linear_eq_lem_3368 (fun v core_arithmetic_eq_lem_15176 => par _ (hz v core_arithmetic_eq_lem_15176)) s) (par y hy.mem), ← e, ← one]
      refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v _ => ?_
      by_cases core_arithmetic_eq_lem_15176 : v = a
      · simp [core_arithmetic_eq_lem_15176, ha]
      · simp [core_arithmetic_eq_lem_15176]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.convex_measure_mem_lem_14 hy' fun _ _ => rfl, ← e]
  exact convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => (ite_eq_left core_arithmetic_eq_lem_15176).symm

theorem combinatorics_graph_eventually_lem_26 (h : ∀ s ∉ N, convexMeasureDef_844 p N z s = convexMeasureDef_844 p N z' s) : submoduleDef p N z = submoduleDef p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) = r) → tensorLiouvilleDef_126 (submoduleDef p N z) (submoduleDef p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((submoduleDef p N z).tendsto_eq_lem_522 (submoduleDef p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [convex_measure_eq_lem_6696, ← h s hs, convex_measure_eq_zero_lem_266, hr s hs]))
  have left := prod _ fun s _ => (convex_measure_ne_lem_92 p N z s).symm
  have right := prod _ fun s hs => (congrArg norm_integral_eq_of_measurable_lem (h s hs)).trans (convex_measure_ne_lem_92 p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [abs_le_lem_16]
  linarith

theorem combinatorics_graph_eq_of_zmod_lem_26 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (AlgClosureLoc6 p) → M.F) (s) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s) = zmodDef_6 p C (fun v => z (linear_recurrence_le_lem p v)) s :=
  convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective]
end Curves

variable {W : primeZmodDef_40 p} {j : ℕ}

theorem combinatorics_graph_eq_lem_5756 (σ : convexMeasureDef_312) (N) (z : OnePoint (AlgClosureLoc6 p) → W.M.F) (s) :
    σ • convexMeasureDef_844 p N z s = convexMeasureDef_844 p N (fun v => σ • z v) s :=
  (convex_measure_prop_lem_1358 p _ _ _ (W.act.hom σ) (W.prop_fld_1460 σ Unit)).symm

variable [W.IsDense] {g : MatrixLinearNs806 p j} {β : OnePoint (AlgClosureLoc6 p) → ℕ →₀ ℝ} {z : OnePoint (AlgClosureLoc6 p) → W.M.F}

theorem sum_mem_lem_1090 {d : ℕ} {N : Finset (OnePoint (AlgClosureLoc6 p))} (hz : ∀ v ∈ N, IsConvexMeasureEqPred d g (β v) (z v)) (s) :
    IsConvexMeasureEqPred d g (∑ v ∈ N, β v) (convexMeasureDef_844 p N z s) := by
  obtain ⟨I, on, hI⟩ := core_arithmetic_exists_lem_460 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).1
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    combinatorics_graph_prop_lem_636 (disjoint_eq_lem_36 _) (fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_982.1 (hz v core_arithmetic_eq_lem_15176)).2.1) s, fun σ hσ => ?_⟩
  · rw [combinatorics_graph_eq_lem_5756]
    exact convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => on v core_arithmetic_eq_lem_15176 a I' ha hd
  · rw [← combinatorics_graph_eq_of_sum_lem_12 core_arithmetic_eq_lem_9846 (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_mem_lem_72 (on v core_arithmetic_eq_lem_15176) hI g) (fun v => core_arithmetic_eq_lem_15524 convexMeasureDef_400 g (β v))
      (sum_mem_lem_826 convexMeasureDef_400 g N β), combinatorics_graph_eq_lem_5756]
    exact convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_982.1 (hz v core_arithmetic_eq_lem_15176)).2.2 σ hσ

variable {D : ConvexMeasureNs90 W} {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
include h hG

theorem sum_mem_lem_650 {N : Finset (OnePoint (AlgClosureLoc6 p))} (hz : ∀ v ∈ N, MatrixLinearNs606 G g (β v) (z v)) (s) :
    MatrixLinearNs606 G g (∑ v ∈ N, β v) (convexMeasureDef_844 p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, supp_eventually_lem_6 g (∑ v ∈ N, β v)] with d a b
  have prec := sum_mem_lem_1090 (fun v core_arithmetic_eq_lem_15176 => (a v core_arithmetic_eq_lem_15176).1) s
  refine ⟨prec, le_antisymm (matrix_linear_le_of_supp_lem h hG b.1 b.2 prec) ?_⟩
  rw [sum_mem_lem_922 h hG b.1, ← Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => (a v core_arithmetic_eq_lem_15176).2, convex_measure_eq_lem_500]
  simpa only [convex_measure_eq_lem_500 (convexMeasureDef_100 G d)] using sum_le_lem_424 p N z s (convexMeasureDef_100 G d)

theorem combinatorics_graph_eq_of_zmod_lem_148 (O : ConvexMeasureNs1798 D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (linear_recurrence_le_lem p), MatrixLinearNs606 G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.matrixLinearDef_1292 (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s)) = convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => O.matrixLinearDef_1292 (z v)) (linear_recurrence_le_lem p s) := by
  rw [combinatorics_graph_eq_of_zmod_lem_26, combinatorics_graph_eq_of_zmod_lem_26]
  exact card_eq_of_zmod_lem_22 h hG O.T C (fun v core_arithmetic_eq_lem_15176 => hz _ (Finset.mem_map_of_mem _ core_arithmetic_eq_lem_15176)) s

theorem combinatorics_graph_eq_of_card_zmod_lem (O : ConvexMeasureNs1798 D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (linear_recurrence_le_lem p), MatrixLinearNs606 G g (β v) (z v)) {s} (hs : s ∉ C.map (linear_recurrence_le_lem p)) :
    O.matrixLinearDef_1292 (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z s) = convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => O.matrixLinearDef_1292 (z v)) s := by
  refine convex_measure_eq_of_card_lem_2 p _ z O.T.matrixLinearDef_1292 (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [convex_measure_le_lem_3820 p _ _ s (linear_recurrence_le_lem p OnePoint.infty), convex_measure_le_lem_3820 p _ z s (linear_recurrence_le_lem p OnePoint.infty),
    ← combinatorics_graph_eq_of_zmod_lem_148 h hG O hz, O.convex_measure_eq_lem_6682]

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
