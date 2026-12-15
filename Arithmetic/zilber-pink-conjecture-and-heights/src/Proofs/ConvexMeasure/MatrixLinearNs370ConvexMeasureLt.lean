module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618LinIndepZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (core_arithmetic_eq_lem_1588)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ}

theorem convex_measure_lt_lem_406 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ coreArithmeticDef_804 η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    IsConvexMeasureEqZeroPred18 η l j ϱ γ i μ = if i < j then ϱ * convexMeasureDef_566 η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - convexMeasureDef_566 η l μ) = 0 := by
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l
    · simp [convexMeasureDef_566, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * convexMeasureDef_566 η l μ = γ μ := by
    by_cases hμ : μ ∈ coreArithmeticDef_804 η l
    · simp [convexMeasureDef_566, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold IsConvexMeasureEqZeroPred18
  split_ifs <;> simp [h0, h1] <;> omega
theorem convex_measure_eq_lem_3830 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ coreArithmeticDef_804 η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ IsConvexMeasureEqZeroPred18 η l j ϱ γ = IsConvexMeasureEqZeroPred18 η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ coreArithmeticDef_804 η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ IsConvexMeasureEqZeroPred18 η l j ϱ γ i μ = IsConvexMeasureEqZeroPred18 η l j c ((fun _ => c) ⊓ γ) i μ
  rw [convex_measure_lt_lem_406 hγ, convex_measure_lt_lem_406 hγ']
  split_ifs
  · by_cases hμ : μ ∈ coreArithmeticDef_804 η l
    · simp [convexMeasureDef_566, Set.indicator_of_mem hμ, le]
    · simp [convexMeasureDef_566, Set.indicator_of_notMem hμ]
  · rfl
  · simp
omit [Fact p.Prime] in
theorem integrable_eq_lem_228 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
theorem integral_le_lem_72 (h : ConvexMeasureNs1122 p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • IsSuppAbsLePred η l) μ : ℝ) - (l.toNNReal • convexMeasureDef_566 η l) μ) ^ 2 ∂zmodDef_38 p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.sum_le_lem_8]
  have hw : MeasurableSet (coreArithmeticDef_804 η l) := measurableSet_Ioo
  calc _ = ∫ μ in coreArithmeticDef_804 η l, (max (l - ρ * IsSuppAbsLePred η l μ) 0) ^ 2 ∂zmodDef_38 p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ coreArithmeticDef_804 η l
        · simp only [Set.indicator_of_mem hμ, convexMeasureDef_566, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * IsSuppAbsLePred η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : IsSuppAbsLePred η l μ = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            exact hμ ((h.convex_measure_le_lem_36 μ).2.1 (pos_iff_ne_zero.2 coeff_ne_zero_of_val_lem))
          simp [Set.indicator_of_notMem hμ, convexMeasureDef_566, hψ]
    _ ≤ _ := h.integral_le_lem_68 (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j} {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l)
  (hG : CoreArithmeticNs3170 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : ConvexMeasureNs1340 W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem integral_eq_lem_60 (hx' : O.Lift ϱ β' x') {L} (hL : MatrixLinearNs1134 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂zmodDef_38 p := by
  rw [hx.convex_measure_eq_lem_124 h hG hx' hL]
  exact MatrixLinearNs1332.integral_eq_lem_270 hx.convex_measure_ne_zero_lem_166 hx'.convex_measure_ne_zero_lem_166 hL h
theorem convex_measure_eq_lem_2144 (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ coreArithmeticDef_804 η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (exp_le_of_measurable_lem W c x) := by
  have hp : 3 ≤ p := by have := h.val_fld_5902; omega
  have hδ : ConvexMeasureNs1140 p ((fun _ => c) ⊓ β) := (ConvexMeasureNs1140.const c).min hx.convex_measure_ne_zero_lem_166.1
  have h0 : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 0)
  have hm := convex_measure_eq_lem_2622 hx.convex_measure_eq_lem_1910.eqv c
  set Q := exp_le_of_measurable_lem W c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) with hQ
  set ξ := c • O.G' (convexMeasureDef_40 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (O.G' (convexMeasureDef_40 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 0)).convex_measure_ne_zero_lem_166 hδ).1 _ (by simp)
  have h_step_hyp_53830 : norm_integral_eq_of_measurable_lem ξ ^ 2 =
      c * c * (j * absDef_16 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_1146, matrix_linear_eq_zero_lem_1342, convex_measure_eq_lem_6884, mul_pow, integral_le_lem_94 h hG, ← convex_measure_eq_zero_lem_266,
      O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hδ hδ (by simp)]
    ring
  have up := IsAbsPropPred D c (convex_measure_eq_lem_7244 hx.convex_measure_ne_zero_lem_166) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [convex_measure_lt_lem_406 supp]
      split_ifs
      · by_cases hμ : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, hμ]
      · exact hβ μ
      · exact zero_le) hx.convex_measure_eq_lem_1910.eqv hx.sum_ne_zero_of_abs_lem matrix_linear_exists_lem_640
  rw [convex_measure_eq_lem_3830 supp le, ← hQ, ← matrix_linear_le_lem_12, ← convex_measure_eq_zero_lem_266 (matrix_linear_le_lem_12 ..), integral_eq_of_zmod_lem_4 h hδ hδ h0,
    ← O.schemes_curves_eq_lem_2 h hG, ← h_step_hyp_53830] at up
  have lim := (matrix_linear_exists_lem_640 (p := p) (j := j)).tendsto_eq_lem_70 hx.convex_measure_eq_lem_1910.eqv c
  have mem : ∀ i, convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 (i + 1))) ∈ IsAbsExistsPred384 G 1 := fun i =>
    subset_closure ⟨_, matrix_linear_prop_lem_2122 h hG hx i.succ_ne_zero hc le⟩
  have cone := closed_eq_lem_12 h hG (1 : MatrixLinearNs806 p j)
  have h_eq_hyp_1568 := fun N => (convex_measure_le_of_sum_lem_12 _ N).2.2.2 _ (cone.1.convex_measure_eq_of_closed_lem cone.2) fun i _ => mem i
  have h_mem_hyp_376 : Q ∈ IsAbsExistsPred384 G 1 := cone.2.mem_of_tendsto lim (.of_forall h_eq_hyp_1568)
  have low : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 Q) ξ := by
    have lim' : Tendsto (fun N => O.matrixLinearDef_1292 (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 (i + 1)))) N))
        atTop (𝓝 (O.matrixLinearDef_1292 Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (matrix_linear_eq_lem_7658 h hG O.T (h_eq_hyp_1568 N) h_mem_hyp_376).1.symm)
    refine ge_of_tendsto' ((cont_eq_lem_206.tendsto (O.matrixLinearDef_1292 Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, ConvexMeasureNs1798.matrixLinearDef_1292, matrix_linear_eq_lem_6708 h hG O.T mem]
    refine le_trans ?_ ((convex_measure_le_of_sum_lem_12 _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h_step_hyp_53830.trans_le (sum_le_lem_4 h hG hx i.succ_ne_zero le)
  have h_eq_hyp_8096 : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 Q) = norm_integral_eq_of_measurable_lem Q := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ Q 0).2
  have matrixDetDef_12 : O.matrixLinearDef_1292 Q = ξ := convex_measure_eq_lem_4748 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1
    (by rw [h_eq_hyp_8096]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have h_step_hyp_51630 : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 0))) Q (matrix_linear_le_lem_12 D η l j c ((fun _ => c) ⊓ β) (artinGaloisDef_1418 (convexMeasureDef_40 0))) := by
    rw [← h_eq_hyp_8096, matrixDetDef_12, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have norm_sum_eq_lem_28 : ∀ L, MatrixLinearNs1134 L →
      MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (exp_le_of_measurable_lem W c x L) (matrix_linear_le_lem_12 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 h0 hL
    rw [← zmod_eq_lem_108 _ g _ h0, ← hm g _ h0, matrix_linear_le_lem_12, ← (convex_measure_eq_lem_2480 (convex_measure_eq_lem_7244 hδ)).eqv g _ h0, MatrixLinearExpansionNs,
      convex_measure_eq_lem_4702]
    exact h_step_hyp_51630
  have prop_fld_1360 := O.convex_measure_prop_lem_1486 h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, core_arithmetic_eq_lem_1588 hx.convex_measure_eq_lem_1910.eqv c, fun L hL => ?_, matrixDetDef_12, norm_sum_eq_lem_28⟩
  · simpa using ((norm_sum_eq_lem_28 L hL).zmodZmodDef_58 hL hp (convex_measure_eq_lem_7244 hδ)).1 0
  · obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 h0 hL
    rw [← hm g _ h0, ← prop_fld_1360.convex_measure_eq_lem_1910.eqv g _ h0, convex_measure_eq_lem_3466]
    refine (matrix_linear_eq_lem_7658 h hG O.T h_mem_hyp_376 (subset_closure ⟨_, prop_fld_1360.integral_eq_lem_192 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← ConvexMeasureNs1798.matrixLinearDef_1292, matrixDetDef_12, convex_measure_eq_lem_500]
    exact (tendsto_exists_lem_58 (O.G' (convexMeasureDef_40 0)) _ c).trans (by rw [matrix_linear_eq_zero_lem_1342, integral_le_lem_94 h hG, add_zero])
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
