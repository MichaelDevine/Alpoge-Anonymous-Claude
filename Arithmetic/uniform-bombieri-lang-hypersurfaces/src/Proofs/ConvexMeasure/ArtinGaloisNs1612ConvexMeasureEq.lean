module
public import Proofs.CoreArithmetic.CoreArithmeticNs2898GeneralPosition
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786LogSumLe
import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612
open MatrixLinearNs370 hiding artin_galois_eq_lem_56
open Heights.CombinatoricsGraphNs786

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance measurable_integral_le_lem : IsFiniteMeasure (zmodDef_38 p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem convex_measure_eq_zero_lem_476 : zmodDef_38 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := ConvexMeasureNs2046.convex_measure_eq_zero_lem_476
theorem cont_lt_lem {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂zmodDef_38 p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem convex_measure_le_lem_3360 (hη : 0 < η) (hl : 0 < l) : lo η l < polynomial_rings_prop_lem_12 η l := by
  rw [lo, polynomial_rings_prop_lem_12]
  nlinarith
theorem convex_measure_le_lem_874 (hη : 0 < η) (hl : 0 < l) (h : coreArithmeticDef_804 η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ polynomial_rings_prop_lem_12 η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (convex_measure_le_lem_3360 hη hl)).1 h
theorem convex_measure_prop_lem_1442 (hp : 7 ≤ p) (hη : 0 < η) (val_fld_128 : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ polynomial_rings_prop_lem_12 η l ≤ p / 2) :
    ConvexMeasureNs1122 p η l := by
  rw [lo, polynomial_rings_prop_lem_12] at h
  exact ⟨hp, hη, val_fld_128, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sum_mem_lem_1252 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ coreArithmeticDef_804 η l) : (∑ l ∈ Λ, c l • convexMeasureDef_566 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [convexMeasureDef_566, Set.indicator_of_notMem fun hμ' => e (CoreArithmeticNs2898.abs_eq_zero_lem_114 hd hl' hl hμ' hμ)]]
  simp [convexMeasureDef_566, hμ]
theorem sum_eq_zero_lem_38 {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ coreArithmeticDef_804 η l) :
    (∑ l ∈ Λ, c l • convexMeasureDef_566 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [convexMeasureDef_566, hμ l hl]

def abelian_heights_le_lem_14 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (artin_galois_eq_lem_56 η - 1)⌉₊
open Classical in
def card_le_lem_4 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (abelian_heights_le_lem_14 p η)).image (polynomial_rings_prop_lem_22 1 η 2)).filter fun l => coreArithmeticDef_804 η l ⊆ U
def matrix_linear_eq_lem_192 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ card_le_lem_4 p U η, g (lo η l) • convexMeasureDef_566 η l

theorem convex_measure_exists_lem_514 (hl : l ∈ card_le_lem_4 p U η) : coreArithmeticDef_804 η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem polynomial_rings_exists_lem_780 (hl : l ∈ card_le_lem_4 p U η) : ∃ k, polynomial_rings_prop_lem_22 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem convex_measure_eq_zero_lem_934 (hμ : μ ∉ U) : matrix_linear_eq_lem_192 p U η g μ = 0 :=
  sum_eq_zero_lem_38 _ fun _ hl h => hμ (convex_measure_exists_lem_514 hl h)

section ConvexMeasureNs1194
variable (hη : 0 < η) (val_fld_128 : η < 1 / 4)
include hη val_fld_128

theorem convex_measure_lt_lem_254 (hl : l ∈ card_le_lem_4 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := polynomial_rings_exists_lem_780 hl
  have := one_pos.trans (combinatorics_graph_le_lem_1278 hη val_fld_128).1
  exact div_pos (by positivity) (by linarith)
theorem convex_measure_le_lem_2626 : ∀ l ∈ card_le_lem_4 p U η, ∀ l' ∈ card_le_lem_4 p U η, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := polynomial_rings_exists_lem_780 hl
  obtain ⟨k', rfl⟩ := polynomial_rings_exists_lem_780 hl'
  rw [combinatorics_graph_le_lem_2980, combinatorics_graph_eq_lem_5278 val_fld_128]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (combinatorics_graph_le_lem_1278 hη val_fld_128).1.le
    ((combinatorics_graph_prop_lem_1484 (by norm_num) hη val_fld_128 two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem convex_measure_le_lem_4254 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : CoreArithmeticNs2898.CoreArithmeticNs3062 p η (card_le_lem_4 p U η) :=
  ⟨fun _ hl => convex_measure_prop_lem_1442 hp hη val_fld_128 (convex_measure_lt_lem_254 hη val_fld_128 hl)
    (convex_measure_le_lem_874 hη (convex_measure_lt_lem_254 hη val_fld_128 hl) ((convex_measure_exists_lem_514 hl).trans hU)), convex_measure_le_lem_2626 hη val_fld_128⟩

theorem convex_measure_le_lem_692 : (p : ℝ) ≤ artin_galois_eq_lem_56 η ^ abelian_heights_le_lem_14 p η := by
  have r := (combinatorics_graph_le_lem_1278 hη val_fld_128).1
  have many : p / (artin_galois_eq_lem_56 η - 1) ≤ abelian_heights_le_lem_14 p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := artin_galois_eq_lem_56 η) (by linarith) (abelian_heights_le_lem_14 p η)]

theorem convex_measure_exists_lem_476 (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * artin_galois_eq_lem_56 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ matrix_linear_eq_lem_192 p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := combinatorics_graph_le_lem_1278 hη val_fld_128
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < artin_galois_eq_lem_56 η ^ k := by positivity
  have h_step_hyp_42744 : lo η (polynomial_rings_prop_lem_22 1 η 2 k) = 2 * artin_galois_eq_lem_56 η ^ k := by rw [combinatorics_graph_eq_lem_5278 val_fld_128, one_mul]
  have h_step_hyp_34268 : polynomial_rings_prop_lem_12 η (polynomial_rings_prop_lem_22 1 η 2 k) = 2 * artin_galois_eq_lem_56 η ^ (k + 1) := by rw [combinatorics_graph_le_lem_2980, one_mul]
  have mem : μ ∈ coreArithmeticDef_804 η (polynomial_rings_prop_lem_22 1 η 2 k) := by
    rw [coreArithmeticDef_804, h_step_hyp_42744, h_step_hyp_34268]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * artin_galois_eq_lem_56 η ^ (k + 1) - 2 * artin_galois_eq_lem_56 η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < abelian_heights_le_lem_14 p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (convex_measure_le_lem_692 hη val_fld_128))
    linarith [hμ.1, hμ.2]
  have sub : coreArithmeticDef_804 η (polynomial_rings_prop_lem_22 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [coreArithmeticDef_804, h_step_hyp_42744, h_step_hyp_34268] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sum_mem_lem_1252 (convex_measure_le_lem_2626 hη val_fld_128) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [h_step_hyp_42744, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem submodule_le_of_witt_mvpoly_lem (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    matrix_linear_eq_lem_192 p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ card_le_lem_4 p U η, μ ∈ coreArithmeticDef_804 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := convex_measure_le_lem_874 hη (convex_measure_lt_lem_254 hη val_fld_128 hl) ((convex_measure_exists_lem_514 hl).trans hU)
    refine (sum_mem_lem_1252 (convex_measure_le_lem_2626 hη val_fld_128) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sum_eq_zero_lem_38 _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end ConvexMeasureNs1194

def IsConvexMeasureLePred64 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem convex_measure_lt_lem_244 (n : ℕ) : 0 < IsConvexMeasureLePred64 n := by unfold IsConvexMeasureLePred64; positivity
theorem convex_measure_le_lem_1706 (n : ℕ) : IsConvexMeasureLePred64 n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [IsConvexMeasureLePred64]
  linarith
theorem tendsto_eq_lem_340 : Tendsto IsConvexMeasureLePred64 atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem tendsto_log_eq_lem_14 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * artin_galois_eq_lem_56 (IsConvexMeasureLePred64 n) ^ k) :
    Tendsto (fun n => matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => IsConvexMeasureLePred64 n * μ) atTop (𝓝 0) := by simpa using tendsto_eq_lem_340.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := convex_measure_exists_lem_476 (g := g) (convex_measure_lt_lem_244 n) (convex_measure_le_lem_1706 n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [convex_measure_eq_zero_lem_934 hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem cont_tendsto_integral_subset_lem : ConvexMeasureNs1140 p (matrix_linear_eq_lem_192 p U η g) := CoreArithmeticNs2898.sum_mem_lem_248 fun l _ => (convex_measure_eq_lem_6614 η l).smul _

theorem tendsto_integral_eq_lem_8 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : ConvexMeasureNs1140 p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ : ℝ) ^ 2 ∂zmodDef_38 p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := zmodDef_38 p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      cont_tendsto_integral_subset_lem.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (convex_measure_eq_zero_lem_476 (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ : ℝ) ≤ C := submodule_le_of_witt_mvpoly_lem (convex_measure_lt_lem_244 n) (convex_measure_le_lem_1706 n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (matrix_linear_eq_lem_192 p U (IsConvexMeasureLePred64 n) g μ).coe_nonneg]
  · filter_upwards [cont_lt_lem (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * artin_galois_eq_lem_56 (IsConvexMeasureLePred64 q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (tendsto_log_eq_lem_14 hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem convex_measure_eq_lem_7418 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : ConvexMeasureNs1140 p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ CoreArithmeticNs2898.CoreArithmeticNs3062 p η Λ ∧ (∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • convexMeasureDef_566 η l) μ : ℝ) ^ 2 ∂zmodDef_38 p < ε := by
  obtain ⟨n, coreArithmeticDef_826, close⟩ := ((tendsto_eq_lem_340.eventually_lt_const hε).and
    ((tendsto_integral_eq_lem_8 hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨IsConvexMeasureLePred64 n, card_le_lem_4 p U (IsConvexMeasureLePred64 n), coreArithmeticDef_826, convex_measure_le_lem_4254 (convex_measure_lt_lem_244 n) (convex_measure_le_lem_1706 n) hp hU',
    fun _ => convex_measure_exists_lem_514, close⟩

end PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612
