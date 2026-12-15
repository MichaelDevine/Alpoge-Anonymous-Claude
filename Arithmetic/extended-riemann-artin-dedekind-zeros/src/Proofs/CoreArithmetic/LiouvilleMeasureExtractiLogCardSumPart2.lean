module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiEuclidMatrixLePart2
import Proofs.ConvexMeasure.ConvexMeasureGlueNsGlueConvexMeasureGluePart2
import Proofs.CoreArithmetic.ConvexMeasureGlueNsTendsto32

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
    TensorLiouvilleNs56 r (fun j => IsCombinatoricsGraphLePred62 (x j)) (fun j => IsCombinatoricsGraphLePred62 (x j))
      fun j j' => ConvexMeasureNs406.integralDef_18 I (x j) (x j') := by
  have hP : ∀ j, CombinatoricsGraphNs406 I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, h_poly_hyp_58, ξ₁, h₀, h₁⟩ := convex_measure_exists_lem_466 (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else h_poly_hyp_58
  have hL : ∀ j, c.ConvexMeasureNs412 (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := tendsto_log_le_lem c
  refine tensor_liouville_prop_of_matrix_tendsto_lem F n c.e c.polynomial_rings_lt_lem_40 hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).integralDef_18 (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).IsCombinatoricsGraphLePred62 _) fun _ => (hP _).IsCombinatoricsGraphLePred62 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, CombinatoricsGraphNs772 ((tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 (x p.1) p.2.1)).up s)
      (((IsTensorLiouvillePropPred10 (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).tensorLiouvilleDef_10 R.e) :=
    fun p => (R.statement_type_bridge ((hL p.1).IsCombinatoricsGraphLePred62 p.2.1.2) ((hP p.1).IsCombinatoricsGraphLePred62 _).1.1).up
  exact (core_arithmetic_eq_of_matrix_lem_498 F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (tensor_liouville_eq_of_matrix_lem_24 F R.e 1 1 _ _ m)

theorem CombinatoricsGraphNs448.add (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658) (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I' x')
    (hd : Disjoint I I') :
    TensorLiouvilleNs56 r (fun j => IsCombinatoricsGraphLePred62 (![x, x', x.add x'] j)) (fun j => IsCombinatoricsGraphLePred62 (![x, x', x.add x'] j))
      !![ConvexMeasureNs406.integralDef_18 I x x, 0, ConvexMeasureNs406.integralDef_18 I x x;
        0, ConvexMeasureNs406.integralDef_18 I' x' x', ConvexMeasureNs406.integralDef_18 I' x' x';
        ConvexMeasureNs406.integralDef_18 I x x, ConvexMeasureNs406.integralDef_18 I' x' x',
        ConvexMeasureNs406.integralDef_18 I x x + ConvexMeasureNs406.integralDef_18 I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := convex_measure_exists_lem_466 hx hx hx.combinatorics_graph_le_lem_182
  obtain ⟨c', val_fld_48, -, h_step_hyp_30254, -⟩ := convex_measure_exists_lem_466 hx' hx' hx'.combinatorics_graph_le_lem_182
  obtain ⟨n, hR, hn⟩ := tendsto_log_le_lem c
  obtain ⟨n', hR', hn'⟩ := tendsto_log_le_lem c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, IsCombinatoricsGraphLePred62 z 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun _ => ite_eq_left le_rfl
  have h_mem_hyp_3566 : ∀ t y, IsCombinatoricsGraphLePred62 (![x, x', x.add x'] t) y =
      (IsCombinatoricsGraphLePred62 x (y * α t)).add (IsCombinatoricsGraphLePred62 x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, convex_measure_eq_lem_310, combinatorics_graph_eq_lem_4610]
  refine tensor_liouville_prop_of_matrix_tendsto_lem F (fun j => core_arithmetic_exists_of_log_surj_lem (n j) (n' j)) (core_arithmetic_exists_of_log_surj_lem c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => core_arithmetic_exists_of_log_surj_lem (α t • ξ) (α' t • val_fld_48)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [convex_measure_eq_lem_3258, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.polynomial_rings_lt_lem_40 p
  · exact c'.polynomial_rings_lt_lem_40 p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (h_step_hyp_30254.nonneg p)
  · rw [sum_eq_lem_1030, hξ.integralDef_18 hξ hx hx, h_step_hyp_30254.integralDef_18 h_step_hyp_30254 hx' hx']
    simp only [convex_measure_eq_lem_3258, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [h_mem_hyp_3566]
  refine tendsto_prop_lem_32 (h (I ∪ I') _ _ m (fun _ => (hx.IsCombinatoricsGraphLePred62 _).add (hx'.IsCombinatoricsGraphLePred62 _))
    fun _ => (hx.IsCombinatoricsGraphLePred62 _).add (hx'.IsCombinatoricsGraphLePred62 _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (combinatorics_graph_eventually_of_matrix_disjoint_lem F hd
    (fun k => ⟨(IsCombinatoricsGraphLePred62 x ((b k).2.1 * α (b k).1), IsCombinatoricsGraphLePred62 x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(IsCombinatoricsGraphLePred62 x ((a i).2.1 * α (a i).1), IsCombinatoricsGraphLePred62 x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.IsCombinatoricsGraphLePred62 _, hx'.IsCombinatoricsGraphLePred62 _⟩) (fun _ => ⟨hx.IsCombinatoricsGraphLePred62 _, hx'.IsCombinatoricsGraphLePred62 _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, CombinatoricsGraphNs772 (((tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x (p.2.1 * α p.1))).mul
      (tensorLiouvilleDef_174 I' j (IsCombinatoricsGraphLePred62 x' (p.2.1 * α' p.1)))).up s) e ∧ CombinatoricsGraphNs772 e (((IsTensorLiouvillePropPred10 (core_arithmetic_exists_of_log_surj_lem (n j) (n' j)) j
      ((p.2.1 : ℝ) • core_arithmetic_exists_of_log_surj_lem (α p.1 • ξ) (α' p.1 • val_fld_48))).up s).tensorLiouvilleDef_10
      ((R.e.prodCongr R'.e).trans (IsConvexMeasureIffPred10 (n j) (n' j)))) := fun p s => by
    rw [abs_eq_lem_996, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.convex_measure_exists_lem_526 R' (hξ.IsCombinatoricsGraphLePred62 (mul_nonneg p.2.1.2 (hα p.1).1))
      (h_step_hyp_30254.IsCombinatoricsGraphLePred62 (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.IsCombinatoricsGraphLePred62 _).1.1 (hx'.IsCombinatoricsGraphLePred62 _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE h_exp_le_hyp_114 using hS
  have hQ := (core_arithmetic_eq_of_matrix_lem_498 F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((core_arithmetic_eq_of_matrix_lem_498 F one_pos (fun k => h_exp_le_hyp_114 (b k) _) (fun i => h_exp_le_hyp_114 (a i) _) m).trans
      (tensor_liouville_eq_of_matrix_lem_24 F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction
