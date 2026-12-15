module
public import Proofs.CoreArithmetic.MatrixLinearNs370GeneralPosition
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogSumLe
import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (artin_galois_eq_lem_56)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612
open _root_.PlacedTensorLiouville
open _root_.PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370 hiding artin_galois_eq_lem_56
open _root_.PlacedTensorLiouville.MatrixLinearNs370 hiding artin_galois_eq_lem_56
open Heights.CombinatoricsGraphNs786

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance measurable_integral_le_lem : IsFiniteMeasure (zmodDef_38 p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem convex_measure_eq_zero_lem_476 : zmodDef_38 p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem cont_lt_lem {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂zmodDef_38 p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem convex_measure_le_lem_3360 (hη : 0 < η) (hl : 0 < l) : lo η l < polynomial_rings_prop_lem_12 η l := by
  unfold lo polynomial_rings_prop_lem_12; nlinarith

theorem convex_measure_le_lem_874 (hη : 0 < η) (hl : 0 < l) (h : coreArithmeticDef_804 η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ polynomial_rings_prop_lem_12 η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (convex_measure_le_lem_3360 hη hl)).1 h

theorem convex_measure_prop_lem_1442 (hp : 7 ≤ p) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (_hl : 0 < l)
    (h : 1 ≤ lo η l ∧ polynomial_rings_prop_lem_12 η l ≤ p) : ConvexMeasureNs1122 p η l where
  val_fld_5902 := hp
  val_fld_3528 := hη
  val_fld_1200 := val_fld_128
  prop_fld_308 := h.1
  hip := h.2

theorem sum_mem_lem_1252 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ coreArithmeticDef_804 η l) : (∑ l ∈ Λ, c l • convexMeasureDef_566 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [convexMeasureDef_566, hμ]
  intro l' hl' ne
  have out : μ ∉ coreArithmeticDef_804 η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [convexMeasureDef_566, out]

theorem sum_eq_zero_lem_38 {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ coreArithmeticDef_804 η l) :
    (∑ l ∈ Λ, c l • convexMeasureDef_566 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [convexMeasureDef_566, hμ l hl]

def abelian_heights_le_lem_14 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (artin_galois_eq_lem_56 η - 1)⌉₊
open Classical in
def card_le_lem_4 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (abelian_heights_le_lem_14 p η)).image (polynomial_rings_prop_lem_22 1 η 1)).filter fun l => coreArithmeticDef_804 η l ⊆ U
def matrix_linear_eq_lem_192 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ card_le_lem_4 p U η, g (lo η l) • convexMeasureDef_566 η l

open Classical in
theorem convex_measure_exists_lem_514 (hl : l ∈ card_le_lem_4 p U η) : coreArithmeticDef_804 η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem polynomial_rings_exists_lem_780 (hl : l ∈ card_le_lem_4 p U η) : ∃ k, polynomial_rings_prop_lem_22 1 η 1 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem convex_measure_eq_zero_lem_934 (hμ : μ ∉ U) : matrix_linear_eq_lem_192 p U η g μ = 0 :=
  sum_eq_zero_lem_38 (fun l => g (lo η l)) fun _ hl h => hμ (convex_measure_exists_lem_514 hl h)

section ConvexMeasureNs1194
variable (hη : 0 < η) (val_fld_128 : η < 1 / 4)
include hη val_fld_128

theorem convex_measure_lt_lem_254 (hl : l ∈ card_le_lem_4 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := polynomial_rings_exists_lem_780 hl
  have := pow_pos (zero_lt_one.trans (combinatorics_graph_le_lem_1278 hη val_fld_128).1) k
  exact div_pos (by linarith) (by linarith)

theorem convex_measure_le_lem_2626 : ∀ l ∈ card_le_lem_4 p U η, ∀ l' ∈ card_le_lem_4 p U η, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := polynomial_rings_exists_lem_780 hl
  obtain ⟨k', rfl⟩ := polynomial_rings_exists_lem_780 hl'
  rw [combinatorics_graph_le_lem_2980, combinatorics_graph_eq_lem_5278 val_fld_128]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (combinatorics_graph_le_lem_1278 hη val_fld_128).1.le ?_) (by norm_num)
  exact (combinatorics_graph_prop_lem_1484 (θ := 1) (by norm_num) hη val_fld_128 one_pos).lt_iff_lt.1 lt

theorem convex_measure_le_lem_4254 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    CoreArithmeticNs2898.CoreArithmeticNs3062 p η (card_le_lem_4 p U η) :=
  ⟨fun _ hl => convex_measure_prop_lem_1442 hp hη val_fld_128 (convex_measure_lt_lem_254 hη val_fld_128 hl)
    (convex_measure_le_lem_874 hη (convex_measure_lt_lem_254 hη val_fld_128 hl) ((convex_measure_exists_lem_514 hl).trans hU)), convex_measure_le_lem_2626 hη val_fld_128⟩

theorem convex_measure_le_lem_692 : (p : ℝ) ≤ artin_galois_eq_lem_56 η ^ abelian_heights_le_lem_14 p η := by
  have r := (combinatorics_graph_le_lem_1278 hη val_fld_128).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (artin_galois_eq_lem_56 η - 1)))
  have hb := one_add_mul_le_pow (a := artin_galois_eq_lem_56 η - 1) (by linarith) (abelian_heights_le_lem_14 p η)
  rw [add_sub_cancel] at hb
  unfold abelian_heights_le_lem_14 at hb ⊢
  linarith

theorem convex_measure_exists_lem_476 (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ artin_galois_eq_lem_56 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ matrix_linear_eq_lem_192 p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have below : artin_galois_eq_lem_56 η ^ k < μ := lt_of_le_of_ne schemes_curves_mem_lem_272 (off k).symm
  have len : 1 * 1 * artin_galois_eq_lem_56 η ^ (k + 1) - 1 * 1 * artin_galois_eq_lem_56 η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ coreArithmeticDef_804 η (polynomial_rings_prop_lem_22 1 η 1 k) := by
    rw [coreArithmeticDef_804, combinatorics_graph_eq_lem_5278 val_fld_128, combinatorics_graph_le_lem_2980]; exact ⟨by linarith, by linarith⟩
  have sub : coreArithmeticDef_804 η (polynomial_rings_prop_lem_22 1 η 1 k) ⊆ U := fun x hx => by
    rw [coreArithmeticDef_804, combinatorics_graph_eq_lem_5278 val_fld_128, combinatorics_graph_le_lem_2980] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have combinatoricsGraphDef_234 : k < abelian_heights_le_lem_14 p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), convex_measure_le_lem_692 hη val_fld_128 (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (polynomial_rings_prop_lem_22 1 η 1 k), ?_,
    sum_mem_lem_1252 (convex_measure_le_lem_2626 hη val_fld_128) (fun l => g (lo η l)) ?_ mem⟩
  · rw [combinatorics_graph_eq_lem_5278 val_fld_128, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 combinatoricsGraphDef_234, rfl⟩, sub⟩

theorem submodule_le_of_witt_mvpoly_lem (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : matrix_linear_eq_lem_192 p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ card_le_lem_4 p U η, μ ∈ coreArithmeticDef_804 η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := convex_measure_le_lem_874 hη (convex_measure_lt_lem_254 hη val_fld_128 hl) ((convex_measure_exists_lem_514 hl).trans hU)
    have logHeightFinrankDef_2 := convex_measure_le_lem_3360 hη (convex_measure_lt_lem_254 hη val_fld_128 hl)
    exact (show matrix_linear_eq_lem_192 p U η g μ = g (lo η l) from
      sum_mem_lem_1252 (convex_measure_le_lem_2626 hη val_fld_128) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show matrix_linear_eq_lem_192 p U η g μ = 0 from sum_eq_zero_lem_38 _ h).trans_le zero_le

end ConvexMeasureNs1194

def IsConvexMeasureLePred64 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem convex_measure_lt_lem_244 (n : ℕ) : 0 < IsConvexMeasureLePred64 n := by unfold IsConvexMeasureLePred64; positivity

theorem convex_measure_le_lem_1706 (n : ℕ) : IsConvexMeasureLePred64 n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold IsConvexMeasureLePred64; linarith

theorem tendsto_eq_lem_340 : Tendsto IsConvexMeasureLePred64 atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem tendsto_log_eq_lem_14 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ artin_galois_eq_lem_56 (IsConvexMeasureLePred64 n) ^ k) :
    Tendsto (fun n => matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, convex_measure_eq_zero_lem_934 hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, h_le_hyp_9148⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => IsConvexMeasureLePred64 n * μ) atTop (𝓝 0) := by
    simpa using tendsto_eq_lem_340.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := convex_measure_exists_lem_476 (g := g) (convex_measure_lt_lem_244 n) (convex_measure_le_lem_1706 n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact h_le_hyp_9148 x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem cont_tendsto_integral_subset_lem : ConvexMeasureNs1140 p (matrix_linear_eq_lem_192 p U η g) :=
  Finset.sum_induction _ (ConvexMeasureNs1140 p) (fun _ _ h h' => h.add h') (ConvexMeasureNs1140.const 0)
    fun l _ => (convex_measure_eq_lem_6614 η l).smul _

theorem tendsto_integral_eq_lem_8 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (hg' : ConvexMeasureNs1140 p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ : ℝ) ^ 2 ∂zmodDef_38 p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂zmodDef_38 p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (cont_tendsto_integral_subset_lem (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (submodule_le_of_witt_mvpoly_lem (convex_measure_lt_lem_244 n) (convex_measure_le_lem_1706 n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ)])
  · filter_upwards [cont_lt_lem (p := p)
      (Set.countable_range fun q : ℕ × ℕ => artin_galois_eq_lem_56 (IsConvexMeasureLePred64 q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (tendsto_log_eq_lem_14 hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem convex_measure_eq_lem_7418 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : ConvexMeasureNs1140 p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ ∧ (∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • convexMeasureDef_566 η l) μ : ℝ) ^ 2 ∂zmodDef_38 p < ε := by
  obtain ⟨n, h1, h2⟩ := ((tendsto_eq_lem_340.eventually (gt_mem_nhds hε)).and
    ((tendsto_integral_eq_lem_8 hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨IsConvexMeasureLePred64 n, _, h1, convex_measure_le_lem_4254 (convex_measure_lt_lem_244 n) (convex_measure_le_lem_1706 n) hp hU', fun _ => convex_measure_exists_lem_514, h2⟩

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612
