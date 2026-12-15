module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiEuclidMatrixLe
import Proofs.ConvexMeasure.ConvexMeasureGlueNsGlueConvexMeasureGlue
import Proofs.TensorLiouville.ConvexMeasureGlueNsTendsto32

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open ConvexMeasureGlueNs

variable {F : Flat} {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CombinatoricsGraphNs448 F r)
include h

theorem CombinatoricsGraphNs448.log_card_sum_le_lem (I : Finset matrixDef_658) (x : Bool → ConvexMeasureNs406 matrixDef_658) (hx : ∀ j, (x j).Chain2)
    (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I (x false) (x true)) :
    TensorLiouvilleNs56 r (fun j => IsCombinatoricsGraphLePred62 (x j)) (fun j => IsCombinatoricsGraphLePred62 (x j)) fun j j' => ConvexMeasureNs406.integralDef_18 I (x j) (x j') := by
  have hon : ∀ o, CombinatoricsGraphNs406 I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : ConvexMeasureNs434 I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.ConvexMeasureNs412 (x o) (ξ o) := by
    obtain ⟨c, ξ, val_fld_48, h₀, h₁⟩ := convex_measure_exists_lem_466 (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ val_fld_48, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := tendsto_log_le_lem c
  refine tensor_liouville_prop_of_matrix_tendsto_lem F n c.e c.polynomial_rings_lt_lem_40 hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).integralDef_18 (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨IsCombinatoricsGraphLePred62 (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨IsCombinatoricsGraphLePred62 (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).IsCombinatoricsGraphLePred62 _) fun i => (hon _).IsCombinatoricsGraphLePred62 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have statement_type_bridge : ∀ o (y : ℝ≥0), CombinatoricsGraphNs772 (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 (x o) y)) ((IsTensorLiouvillePropPred10 (n j) j ((y : ℝ) • ξ o)).tensorLiouvilleDef_10 R.e) :=
    fun o y => R.statement_type_bridge ((hξ o).IsCombinatoricsGraphLePred62 y.2) ((hon o).IsCombinatoricsGraphLePred62 y).1.1
  exact (core_arithmetic_eq_of_matrix_lem_498 F one_pos (fun k => (statement_type_bridge _ _).up _) (fun i => (statement_type_bridge _ _).up _) m).trans
    (tensor_liouville_eq_of_matrix_lem_24 F R.e 1 1 (fun k => (IsTensorLiouvillePropPred10 (n j) j _).up _) (fun i => (IsTensorLiouvillePropPred10 (n j) j _).up _) m)

theorem CombinatoricsGraphNs448.add (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658) (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I' x') (hd : Disjoint I I') :
    TensorLiouvilleNs56 r (fun j => IsCombinatoricsGraphLePred62 (![x, x', x.add x'] j)) (fun j => IsCombinatoricsGraphLePred62 (![x, x', x.add x'] j))
      !![ConvexMeasureNs406.integralDef_18 I x x, 0, ConvexMeasureNs406.integralDef_18 I x x;
        0, ConvexMeasureNs406.integralDef_18 I' x' x', ConvexMeasureNs406.integralDef_18 I' x' x';
        ConvexMeasureNs406.integralDef_18 I x x, ConvexMeasureNs406.integralDef_18 I' x' x', ConvexMeasureNs406.integralDef_18 I x x + ConvexMeasureNs406.integralDef_18 I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := convex_measure_exists_lem_466 hx hx hx.combinatorics_graph_le_lem_182
  obtain ⟨c', val_fld_48, -, h_step_hyp_30254, -⟩ := convex_measure_exists_lem_466 hx' hx' hx'.combinatorics_graph_le_lem_182
  obtain ⟨n, hR, hn⟩ := tendsto_log_le_lem c
  obtain ⟨n', hR', hn'⟩ := tendsto_log_le_lem c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658 := fun o y => (IsCombinatoricsGraphLePred62 x (y * α o), IsCombinatoricsGraphLePred62 x' (y * α' o))
  have hz : ∀ o y, CombinatoricsGraphNs406 I (z o y).1 ∧ CombinatoricsGraphNs406 I' (z o y).2 := fun o y => ⟨hx.IsCombinatoricsGraphLePred62 _, hx'.IsCombinatoricsGraphLePred62 _⟩
  have matrix_linear_le_lem_250 : ∀ o y, (z o y).1.add (z o y).2 = IsCombinatoricsGraphLePred62 (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : ConvexMeasureNs406 matrixDef_658, IsCombinatoricsGraphLePred62 w 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, convex_measure_eq_lem_310, combinatorics_graph_eq_lem_4610]
  refine tensor_liouville_prop_of_matrix_tendsto_lem F (fun j => core_arithmetic_exists_of_log_surj_lem (n j) (n' j)) (core_arithmetic_exists_of_log_surj_lem c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => core_arithmetic_exists_of_log_surj_lem (α o • ξ) (α' o • val_fld_48)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [convex_measure_eq_lem_3258]
    exacts [c.polynomial_rings_lt_lem_40 p, c'.polynomial_rings_lt_lem_40 p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [convex_measure_eq_lem_3258]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [convex_measure_eq_lem_3258]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (h_step_hyp_30254.nonneg p)]
  · rw [sum_eq_lem_1030, hξ.integralDef_18 hξ hx hx, h_step_hyp_30254.integralDef_18 h_step_hyp_30254 hx' hx']
    simp only [convex_measure_eq_lem_3258, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨IsCombinatoricsGraphLePred62 (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨IsCombinatoricsGraphLePred62 (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => matrix_linear_le_lem_250 _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => matrix_linear_le_lem_250 _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_prop_lem_32 (by simpa only [matrix_linear_le_lem_250] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (combinatorics_graph_eventually_of_matrix_disjoint_lem F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have statement_type_bridge : ∀ o (y : ℝ≥0), ∃ e, CombinatoricsGraphNs772 ((tensorLiouvilleDef_174 I j (z o y).1).mul (tensorLiouvilleDef_174 I' j (z o y).2)) e ∧
      CombinatoricsGraphNs772 e ((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem (n j) (n' j)) j ((y : ℝ) • core_arithmetic_exists_of_log_surj_lem (α o • ξ) (α' o • val_fld_48))).tensorLiouvilleDef_10
        ((R.e.prodCongr R'.e).trans (IsConvexMeasureIffPred10 (n j) (n' j)))) := fun o y => by
    rw [abs_eq_lem_996, smul_smul, smul_smul]
    exact R.convex_measure_exists_lem_526 R' (hξ.IsCombinatoricsGraphLePred62 (mul_nonneg y.2 (hα o).1)) (h_step_hyp_30254.IsCombinatoricsGraphLePred62 (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using statement_type_bridge
  exact ((core_arithmetic_eq_of_matrix_lem_498 F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (core_arithmetic_eq_of_matrix_lem_498 F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (tensor_liouville_eq_of_matrix_lem_24 F _ 1 1 (fun k => (IsTensorLiouvillePropPred10 _ j _).up _) (fun i => (IsTensorLiouvillePropPred10 _ j _).up _) m)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
