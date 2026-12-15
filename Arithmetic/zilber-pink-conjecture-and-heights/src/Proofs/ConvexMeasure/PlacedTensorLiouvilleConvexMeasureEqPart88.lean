module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs2058
import Proofs.ConvexMeasure.CoreArithmeticNs3288ConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3288CardEq434Part2
import Proofs.TensorLiouville.CoreArithmeticNs3288ConvexMeasure696Part2
import Proofs.CombinatoricsGraph.ConvexMeasureNs1990CoreArithmetic1216Part2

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
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) :
    w = x ⊞₂ y := by
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) w
  rw [h₁, h₂, CoreArithmeticNs3666.convex_measure_eq_zero_lem] at cn
  have hw : w = CoreArithmeticNs176.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by push_cast at cn; nlinarith [cn]) (sq_nonneg _)))
  rw [hw, convex_measure_le_lem_1232, ← convex_measure_eq_lem_5054, smul_smul]
  norm_num
theorem ConvexMeasureNs454.core_arithmetic_eq_lem_24 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (hm : M.mass_2 = 1)
    {Q : ConvexMeasureNs406 N → Prop} (hQ : CoreArithmeticModelNs6 Q) {F : ConvexMeasureNs406 N → M.F} (h : ConvexMeasureNs454 Q F) :
    F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0 ∧ (∀ x, Q x → (F x).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (F x) = x.norm ∧
      (∀ b, ConvexMeasureNs826.matrixLinearDef_900 ((F x).step b) = IsAbsLePred54 x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.tensorLiouvilleDef_6 ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → ConvexMeasureNs406.CombinatoricsGraphNs962 I x x' →
      tensorLiouvilleDef_126 (F x) (F x') = ConvexMeasureNs406.integralDef_18 I x x' ∧ dist (F x) (F x') = ConvexMeasureNs406.integralDef_16 I x x' ∧
      ∀ ϑ, convexMeasureDef_412 F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ := by
  refine ⟨CoreArithmeticNs3288.integral_ne_zero_lem_4 h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨CoreArithmeticNs3288.integral_eq_lem_164 h hx hx' hc, CoreArithmeticNs3288.convex_measure_eq_lem_124 h hx hx' hc,
      CoreArithmeticNs3288.convex_measure_eq_lem_3838 h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨CoreArithmeticNs3288.integral_eq_lem_234 h hx hI, CoreArithmeticNs3288.witt_subspace_eq_of_matrix_zmod_lem h hx hI, CoreArithmeticNs3288.convex_measure_eq_lem_6322 h hx hI,
    fun ξ hξ => CoreArithmeticNs3288.convex_measure_eq_lem_3224 h hQ hx hξ⟩
private theorem convex_measure_prop_lem_1700 {I : Finset N} {x : ConvexMeasureNs406 N} (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {ϱ : ℝ}
    (h_lt_hyp_82 : 0 ≤ ϱ) :
    (x.lift ϱ I).Chain2 := by
  refine ⟨⟨I, h.lift h_lt_hyp_82⟩, fun t ht => ?_⟩
  simp only [ConvexMeasureNs406.lift, ht, ite_true, ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.2 (t - ϱ) (by linarith), bot_sup_eq]
  exact ConvexMeasureNs1990.combinatorics_graph_le_lem_2908
theorem ConvexMeasureNs2058.convex_measure_eq_lem_320 (m : ConvexMeasureNs2058 N) {I : Finset N} {x : ConvexMeasureNs406 N} (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I)
    (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ m.F x := by
  have yz := (h.combinatorics_graph_prop_lem_1030 le_rfl le_rfl).2.1
  have wittSubspaceDef_1018 := (h.combinatorics_graph_prop_lem_1030 ϱ.2 le_rfl).1
  rw [h.val_eq_zero_of_mvpoly_poly_lem] at yz wittSubspaceDef_1018
  exact CoreArithmeticNs3288.convex_measure_eq_lem_676 m.normal (convex_measure_prop_lem_1700 hx h ϱ.2) hx (ConvexMeasureNs406.convex_measure_lt_lem_286 le_rfl) wittSubspaceDef_1018
    (h.combinatorics_graph_prop_lem_1030 ϱ.2 le_rfl).2.1 yz fun u hu => ConvexMeasureNs406.combinatorics_graph_eq_lem_6142 h hu ϱ.2
theorem ConvexMeasureNs2058.rep (m : ConvexMeasureNs2058 N) : CoreArithmeticNs42 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) m.M m.F :=
  ⟨m.mass, (ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).1, fun _ _ => rfl⟩
private theorem ConvexMeasureNs2058.convex_measure_eq_lem_4152 (m : ConvexMeasureNs2058 N) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : WittSubspaceNs1120 N ρ κ) (g : Equiv.Perm (ConvexMeasureStruct2 N)) (hs : ∀ i, (s.x i).Chain2) (hg : ConvexMeasureNs1526 g) :
    convexMeasureDef_412 m.F (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) = convexMeasureDef_412 m.F s := by
  simp only [convex_measure_eq_lem_5310, diff_matrix_det_eq_lem, IsMatrixCardMatrixLtPred, WittSubspaceNs1120.convexMeasureDef_724, m.move _ _ _ g hs hg]
private theorem ConvexMeasureNs2058.convex_measure_eq_of_disjoint_lem_64 (m : ConvexMeasureNs2058 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (I I' : Finset N) (x' : ConvexMeasureNs406 N) (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2)
    (on : s.ArtinGaloisNs2186 I) (hx' : x'.Chain2) (val_fld_6358 : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    convexMeasureDef_412 m.F (s.convexMeasureDef_724 fun x => x.add x') = convexMeasureDef_412 m.F s := by
  have box := CoreArithmeticNs3288.card_eq_lem_434 m.mass hs.2 (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _)
    (CoreArithmeticNs170.abs_eq_lem_342 _) (fun i a => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨s.x i, a, hs.1 i, on i, rfl⟩)
    (fun a => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x', a, hx', val_fld_6358, rfl⟩) s.β
  simp only [convex_measure_eq_lem_5310, WittSubspaceNs1120.convexMeasureDef_724,
    fun i => m.add I I' (s.x i) x' (hs.1 i) hx' (on i) val_fld_6358 hd]
  rw [box, ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).2.1 x' hx').1, mul_zero, add_zero]
private theorem ConvexMeasureNs2058.witt_subspace_eq_of_mvpoly_poly_lem_350 (m : ConvexMeasureNs2058 N) : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) := by
  refine ⟨convex_measure_eq_lem_780 m.mass _ m.F, fun x β hx => ?_, convex_measure_le_of_matrix_lem_20 m.mass _ m.F,
    convex_measure_le_of_matrix_lem_10 m.mass _ m.F, fun s g hs => m.convex_measure_eq_lem_4152 s g hs.1, m.convex_measure_eq_of_disjoint_lem_64,
    card_eq_lem_354 m.mass _ m.F⟩
  simp only [convex_measure_eq_lem_5310, WittSubspaceNs1120.prod_eq_lem_8, matrix_sum_eq_lem_192 m.mass, zero_add,
    fun j => ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal).2.1 (x j) (hx j)).1]
theorem ConvexMeasureNs2058.convex_measure_eq_lem_1852 (m : ConvexMeasureNs2058 N) : IsModel ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) m.Δ := by
  have facts := ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal
  refine ⟨m.witt_subspace_eq_of_mvpoly_poly_lem_350, m.convex_measure_prop_of_prime_lem, fun s i q hq _ _ => convex_measure_eq_lem_1776 m.mass m.F s i q hq,
    fun s ξ hξ hs => ?_, fun s hs => (convex_eq_lem_22 m.mass hs.2 fun i => m.F (s.x i)).congr
      fun β _ => (convex_measure_eq_lem_5310 m.F (s.convexMeasureDef_232 β)).symm,
    fun I x x' ϑ hx hx' hc => (facts.2.2 I x x' hx hx' hc).2.2 ϑ⟩
  lift ξ to ℝ≥0 using hξ.le
  have e : ∀ i, m.F ((s.x i).tensorLiouvilleDef_6 ξ) = ξ • m.F (s.x i) := fun i =>
    (facts.2.1 (s.x i) (hs.1 i)).2.2.2 ξ (NNReal.coe_pos.1 hξ).ne'
  simp only [convex_measure_eq_lem_5310, WittSubspaceNs1120.tensorLiouvilleDef_6, e]
  exact convex_measure_eq_lem_4340 m.mass hs.2 ξ _ _
theorem sum_exists_of_matrix_tendsto_lem {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (matrix_eq_zero_lem_168 : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧
      MatrixStruct68 v sh w ∧
      d i ≤ matrixDef_120 v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ MatrixStruct68 v sh w ∧ d' ≤ matrixDef_120 v w := by
  refine CoreArithmeticNs3288.sum_exists_of_tendsto_lem (l := l ×ˢ 𝓝[>] 0)
    (fun β => (matrix_eq_zero_lem_168 β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  exact (h.prod_mk self_mem_nhdsWithin).mono fun p hp => hp.1 p.2 hp.2
theorem convex_measure_le_of_matrix_lem_30 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, MatrixStruct68 v sh w → matrixDef_120 v w ≤ C := by
  obtain ⟨C, hC⟩ :=
    CoreArithmeticNs3288.compact_mem_lem.bddAbove_image (CoreArithmeticNs3288.tendsto_sum_eventually_of_cont_matrix_lem v).continuousOn
  exact ⟨C, fun sh w h => hC ⟨w, CoreArithmeticNs3288.measurable_iff_lem h, rfl⟩⟩
theorem log_le_of_matrix_lem_2 {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : MatrixStruct68 (fun _ _ => 1) sh w) :
    matrixDef_120 (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have artin_galois_le_lem_3434 := h.row ()
  simp [matrixDef_120] at artin_galois_le_lem_3434 ⊢
  rw [eq_sub_of_add_eq' artin_galois_le_lem_3434, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.binEntropy_le_log_two
theorem CoreArithmeticNs134.sum_le_lem_1090 {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N} (h : CoreArithmeticNs134 Q f) {ρ κ : Type}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 N ρ κ) (c : ρ → κ) (hs : s.CoreArithmeticModelNs Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  have hx : ∀ j, Q (s.x (c j)) := fun j => hs.1 (c j)
  have le := h.mono s (WittSubspaceNs1120.prod_eq_lem_8 (fun j => s.x (c j)) fun j => s.β (c j)) 1 1
    (Matrix.of fun i j => if i = c j then 1 else 0) hs ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
    (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
  · rwa [h.diag _ _ hx] at le
  · ext j' j
    simp [WittSubspaceNs1120.prod_eq_lem_8, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by by_contra coeff_ne_zero_of_val_lem; exact hq (by simp [coeff_ne_zero_of_val_lem])
    exact ⟨rfl, le_rfl⟩
end PlacedTensorLiouville
