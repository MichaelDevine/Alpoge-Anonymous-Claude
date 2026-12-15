module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1284
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

theorem zmod_eq_of_cont_lem_6 : Continuous fun x : M.F => norm_integral_eq_of_measurable_lem x := by
  unfold norm_integral_eq_of_measurable_lem
  exact continuous_id.dist continuous_const

theorem convex_measure_prop_of_tendsto_abs_lem (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, ConvexMeasureNs1140 p (d v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v))
    (IsHasSumEqPred coreArithmeticDef_926 : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, ConvexMeasureNs1140 p (IsHasSumEqPred k v)) (h_eq_hyp_9468 : ∀ k v, ConvexMeasureNs1140 p (coreArithmeticDef_926 k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(IsHasSumEqPred k v μ : ℝ) - d v μ| ≤ e k ∧ |(coreArithmeticDef_926 k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsHasSumEqPred k v) v ⊞₂ V B (coreArithmeticDef_926 k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, contSumZmodDef N (IsHasSumEqPred k) (coreArithmeticDef_926 k) μ ∂B.m + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, contSumZmodDef N d c μ ∂B.m + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  have h_ne_hyp_374 : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 h_ne_hyp_374).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsHasSumEqPred k v) v ⊞₂ V B (coreArithmeticDef_926 k v)) ⊞₂ y v) s)
      (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (sum_le_lem_1458 N s).trans ?_
    calc ∑ v ∈ N, dist ((matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsHasSumEqPred k v) v ⊞₂ V B (coreArithmeticDef_926 k v)) ⊞₂ y v) ((matrix_linear_prop_of_mvpoly_poly_lem_16 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
          have h1 := convex_measure_le_of_abs_lem B (hdk k v) (hd v) (matrix_linear_ne_zero_of_zmod_lem_20 v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := convex_measure_le_of_abs_lem_6 B (h_eq_hyp_9468 k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (IsHasSumEqPred k v) (absZmodDef_34 v)) (B.F (d v) (absZmodDef_34 v)) + dist (V B (coreArithmeticDef_926 k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsHasSumEqPred k v) v ⊞₂ V B (coreArithmeticDef_926 k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((zmod_eq_of_cont_lem_6.tendsto _).comp ht).pow 2
  choose complexAnalyticDef_62 h_le_hyp_4568 using fun v => (hd v).2
  choose CoreArithmeticNs966 h_compact_hyp_6 using fun v => (hc v).2
  set D := ∑ v ∈ N, (complexAnalyticDef_62 v : ℝ)
  set C := ∑ v ∈ N, (CoreArithmeticNs966 v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, contSumZmodDef N (IsHasSumEqPred k) (coreArithmeticDef_926 k) μ ∂B.m) atTop
      (𝓝 (∫ μ, contSumZmodDef N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (measurable_prop_of_zmod_lem N (fun v => (hdk k v).1) fun v => (h_eq_hyp_9468 k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [integrable_prime_eq_zero_lem_2 B.convex_measure_eq_zero_lem_168] with μ hμ
      rw [Real.norm_of_nonneg (convex_measure_le_of_zmod_lem_16 _ _ _ _)]
      refine card_le_of_zmod_lem_16 hμ (fun v core_arithmetic_eq_lem_15176 => ?_) (fun v core_arithmetic_eq_lem_15176 => ?_)
      · have h1 := le_abs_self ((IsHasSumEqPred k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ complexAnalyticDef_62 v := by exact_mod_cast h_le_hyp_4568 v ⟨μ, hμ, rfl⟩
        have h3 : (complexAnalyticDef_62 v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (complexAnalyticDef_62 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) core_arithmetic_eq_lem_15176
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((coreArithmeticDef_926 k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ CoreArithmeticNs966 v := by exact_mod_cast h_compact_hyp_6 v ⟨μ, hμ, rfl⟩
        have h3 : (CoreArithmeticNs966 v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (CoreArithmeticNs966 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) core_arithmetic_eq_lem_15176
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [integrable_prime_eq_zero_lem_2 B.convex_measure_eq_zero_lem_168] with μ hμ
      have hx : Tendsto (fun k => fun v => IsHasSumEqPred k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => coreArithmeticDef_926 k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (zmodZmodDef_106 N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (zmod_eq_of_cont_lem_4 N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (zmodZmodDef_106 N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold contSumZmodDef
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem integral_eq_of_zmod_lem (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, ConvexMeasureNs1140 p (d v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, contSumZmodDef N d c μ ∂B.m + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose IsHasSumEqPred coreArithmeticDef_926 hdk h_eq_hyp_9468 happ hk using fun k : ℕ => witt_subspace_le_of_matrix_zmod_lem B N s hy d c hd hc (hδ k)
  have h_le_hyp_12408 : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine convex_measure_prop_of_tendsto_abs_lem B N s d c hd hc IsHasSumEqPred coreArithmeticDef_926 hdk h_eq_hyp_9468 (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← h_le_hyp_12408 k]
    exact happ k v μ hμ

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
