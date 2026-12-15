module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs2058
import Proofs.ConvexMeasure.CoreArithmeticNs3288ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs3288CardEq434
import Proofs.TensorLiouville.CoreArithmeticNs3288ConvexMeasure696
import Proofs.CombinatoricsGraph.ConvexMeasureNs1990CoreArithmetic1216

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

theorem CoreArithmeticNs3666.convex_measure_eq_lem_1448 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have det_eq_lem_278 : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_ofNat]
    ring
  rw [box, mid, CoreArithmeticNs3666.convex_measure_eq_lem_5964 _ _ _ (by norm_num)]
  exact convex_measure_eq_lem_4812 (by norm_num) (by rw [det_eq_lem_278, dist_comm, h₁]) (by rw [h₂, ← det_eq_lem_278]; norm_num)
theorem ConvexMeasureNs454.core_arithmetic_eq_lem_24 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (hm : M.mass_2 = 1) {Q : ConvexMeasureNs406 N → Prop}
    (hQ : CoreArithmeticModelNs6 Q) {F : ConvexMeasureNs406 N → M.F} (h : ConvexMeasureNs454 Q F) :
    F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0 ∧ (∀ x, Q x → (F x).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (F x) = x.norm ∧
      (∀ b, ConvexMeasureNs826.matrixLinearDef_900 ((F x).step b) = IsAbsLePred54 x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.tensorLiouvilleDef_6 ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
      tensorLiouvilleDef_126 (F x) (F x') = ConvexMeasureNs406.integralDef_18 I x x' ∧ dist (F x) (F x') = ConvexMeasureNs406.integralDef_16 I x x' ∧
      ∀ ϑ, convexMeasureDef_412 F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ := by
  refine ⟨CoreArithmeticNs3288.integral_ne_zero_lem_4 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨CoreArithmeticNs3288.integral_eq_lem_164 h hx hx' hc, CoreArithmeticNs3288.convex_measure_eq_lem_124 h hx hx' hc, CoreArithmeticNs3288.convex_measure_eq_lem_3838 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨CoreArithmeticNs3288.integral_eq_lem_234 h hx hI, CoreArithmeticNs3288.witt_subspace_eq_of_matrix_zmod_lem h hx hI, CoreArithmeticNs3288.convex_measure_eq_lem_6322 h hx hI, fun _ => CoreArithmeticNs3288.convex_measure_eq_lem_3224 h hQ hx⟩
private theorem convex_measure_prop_lem_1700 {I : Finset N} {x : ConvexMeasureNs406 N} (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {ϱ : ℝ} (h_lt_hyp_82 : 0 ≤ ϱ) :
    (x.lift ϱ I).Chain2 :=
  ⟨⟨I, h.lift h_lt_hyp_82⟩, fun t ht => by
    rw [ConvexMeasureNs406.lift, ite_eq_left ht, ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.2 _ (by linarith), bot_sup_eq, ConvexMeasureNs1990.combinatorics_graph_le_lem_2908]⟩
theorem ConvexMeasureNs2058.convex_measure_eq_lem_320 (m : ConvexMeasureNs2058 N) {I : Finset N} {x : ConvexMeasureNs406 N} (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ m.F x := by
  have below := (h.combinatorics_graph_prop_lem_1030 ϱ.2 le_rfl).1
  have top := (h.combinatorics_graph_prop_lem_1030 le_rfl le_rfl).2.1
  rw [h.val_eq_zero_of_mvpoly_poly_lem] at below top
  exact CoreArithmeticNs3288.convex_measure_eq_lem_676 m.normal (convex_measure_prop_lem_1700 hx h ϱ.2) hx (ConvexMeasureNs406.convex_measure_lt_lem_286 (I := I) le_rfl) below
    (h.combinatorics_graph_prop_lem_1030 ϱ.2 le_rfl).2.1 top fun u hu => ConvexMeasureNs406.combinatorics_graph_eq_lem_6142 h hu ϱ.2
theorem ConvexMeasureNs2058.rep (m : ConvexMeasureNs2058 N) : CoreArithmeticNs42 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) m.M m.F :=
  ⟨m.mass, (ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).1, fun _ _ => rfl⟩
private theorem ConvexMeasureNs2058.convex_measure_eq_lem_4152 (m : ConvexMeasureNs2058 N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ)
    (g : Equiv.Perm (ConvexMeasureStruct2 N)) (hs : ∀ i, (s.x i).Chain2) (hg : ConvexMeasureNs1526 g) :
    convexMeasureDef_412 m.F (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) = convexMeasureDef_412 m.F s := by
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem ConvexMeasureNs2058.convex_measure_eq_of_disjoint_lem_64 (m : ConvexMeasureNs2058 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : WittSubspaceNs1120 N ρ κ) (I I' : Finset N) (x' : ConvexMeasureNs406 N) (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (on : s.ArtinGaloisNs2186 I) (hx' : x'.Chain2)
    (val_fld_6358 : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : convexMeasureDef_412 m.F (s.convexMeasureDef_724 fun x => x.add x') = convexMeasureDef_412 m.F s := by
  have box := CoreArithmeticNs3288.card_eq_lem_434 m.mass hs.2 (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', val_fld_6358, rfl⟩) s.β
  rw [CoreArithmeticNs3288.integral_eq_lem_234 m.normal hx' val_fld_6358, mul_zero, add_zero] at box
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, ← box]
  simp only [WittSubspaceNs1120.convexMeasureDef_724, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) val_fld_6358 hd]
private theorem ConvexMeasureNs2058.witt_subspace_eq_of_mvpoly_poly_lem_350 (m : ConvexMeasureNs2058 N) : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) where
  add := convex_measure_eq_lem_780 m.mass _ _
  diag x β hx := by
    rw [convex_measure_eq_lem_5310]
    refine (matrix_sum_eq_lem_192 m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (WittSubspaceNs1120.prod_eq_lem_8 x β).x j = x j from rfl, CoreArithmeticNs3288.integral_eq_lem_234 m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := convex_measure_le_of_matrix_lem_20 m.mass _ _
  det_eq_lem_342 := convex_measure_le_of_matrix_lem_10 m.mass _ _
  move s g hs := m.convex_measure_eq_lem_4152 s g hs.1
  context := m.convex_measure_eq_of_disjoint_lem_64
  raise := card_eq_lem_354 m.mass _ _
theorem ConvexMeasureNs2058.convex_measure_eq_lem_1852 (m : ConvexMeasureNs2058 N) : IsModel ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) m.Δ where
  witt_subspace_eq_of_mvpoly_poly_lem_350 := m.witt_subspace_eq_of_mvpoly_poly_lem_350
  convex_measure_prop_of_prime_lem := m.convex_measure_prop_of_prime_lem
  unit s i q hq _ _ := convex_measure_eq_lem_1776 m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).tensorLiouvilleDef_6 ξ) = ξ • m.F (s.x i) := fun i =>
      CoreArithmeticNs3288.convex_measure_eq_lem_3224 m.normal convex_measure_eq_lem_2768 (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, ← convex_measure_eq_lem_4340 m.mass hs.2]
    simp only [WittSubspaceNs1120.tensorLiouvilleDef_6, smul]
  convex s hs := (convex_eq_lem_22 m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (convex_measure_eq_lem_5310 m.F (s.convexMeasureDef_232 β)).symm
  pair _ _ _ ϑ hx hx' hc := CoreArithmeticNs3288.convex_measure_eq_lem_3838 m.normal m.mass hx hx' hc ϑ

theorem sum_exists_of_matrix_tendsto_lem {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (matrix_eq_zero_lem_168 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ MatrixStruct68 v sh w ∧
      d i ≤ matrixDef_120 v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ MatrixStruct68 v sh w ∧ d' ≤ matrixDef_120 v w := by
  refine CoreArithmeticNs3288.sum_exists_of_tendsto_lem (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (matrix_eq_zero_lem_168 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem convex_measure_le_of_matrix_lem_30 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, MatrixStruct68 v sh w → matrixDef_120 v w ≤ C :=
  let ⟨C, hC⟩ := CoreArithmeticNs3288.compact_mem_lem.bddAbove_image (CoreArithmeticNs3288.tendsto_sum_eventually_of_cont_matrix_lem v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, CoreArithmeticNs3288.measurable_iff_lem h, rfl⟩⟩
theorem log_le_of_matrix_lem_2 {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : MatrixStruct68 (fun _ _ => 1) sh w) :
    matrixDef_120 (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [matrixDef_120, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem CoreArithmeticNs134.sum_le_lem_1090 {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N} (h : CoreArithmeticNs134 Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (c : ρ → κ) (hs : s.CoreArithmeticModelNs Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [WittSubspaceNs1120.prod_eq_lem_8, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end PlacedTensorLiouville
