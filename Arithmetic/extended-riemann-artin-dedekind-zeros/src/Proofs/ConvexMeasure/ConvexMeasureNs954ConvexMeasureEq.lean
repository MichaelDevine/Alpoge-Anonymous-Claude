module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace ArtinGaloisNs2576

theorem convex_measure_eq_lem_3072 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, h_step_hyp_48252, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (h_step_hyp_48252 j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem convex_measure_prop_lem_740 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a b : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (hb : matrixLinearDef_1292.CoreArithmeticNs2604 b) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem convex_measure_prop_lem_772 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem core_arithmetic_ne_zero_lem_442 {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem contNormDef (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (h_step_hyp_48100.trans H.polynomial_rings_exists_lem_300.1)
  have val_fld_2864 : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have polynomial_rings_eq_lem_1442 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_le_hyp_3986 : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul polynomial_rings_eq_lem_1442 (pow_pos val_fld_2864 10).ne', Real.log_pow]; push_cast; linarith [H.polynomialRingsDef_220]
      · rw [hM, h, Real.log_exp]; linarith
    have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.exp_eventually_lem_18]

end ArtinGaloisNs2576

open ArtinGaloisNs2576

theorem convex_measure_prop_of_zmod_lem_122 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {ζ₁ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g')} {ζ₂ : ZmodLogZmodStruct w sc q' g} {h_step_hyp_56660 : ZmodLogZmodStruct w sc q p}
    {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_2982 : ZmodLogZmodStruct w sc q' ((1 - lam) • g)}
    (hζ₁ : ConvexMeasureNs1482.AbsZmodStruct2 ζ₁) (hζ₂ : ConvexMeasureNs1482.AbsZmodStruct2 ζ₂) (h_step_hyp_40630 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_56660) (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402) (h_step_hyp_26596 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
      ((h_step_hyp_56660.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ⊞₂ (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X')) ≤
      3 * ConvexMeasureNs1482.tendstoDef sc 2 := by
  classical
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_eq_hyp_4346
  have h_step_hyp_29794 : Indep Z X' := ((convex_measure_iff_lem_102).1 h_eq_hyp_4346).2.2
  obtain ⟨h_eq_hyp_98, hYX⟩ := Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 h_step_hyp_29794 (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change MatrixLinearNs1134 (fun o => Z o - ((X' o).val : ZMod q)) at h_eq_hyp_98
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : towerBound → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.toConvexMeasureNs210 with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_4534, h_step_hyp_20778, h_log_le_hyp_132⟩ := contNormDef H
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (h_step_hyp_48100.trans H.polynomial_rings_exists_lem_300.1)
  have h_le_hyp_12938 : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ val_fld_5822)) h_step_hyp_4534)
  obtain ⟨sp, sg, h_eq_hyp_4306, -⟩ := H.convex_measure_eq_lem_2594
  obtain ⟨submoduleDef_184, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have h_le_hyp_7748 : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.prop_fld_1710 j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.matrix_linear_eq_lem_11828 j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.exp_le_lem_62] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.core_arithmetic_le_lem_1050 j μ).trans (h_le_hyp_7748 j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, AnalyticZeroFree.ConvexMeasureNs1910 sc.n a → matrixLinearDef_1292.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.ConvexMeasureNs1206 sc Q a) ∧ (∃ ζ : ZmodLogZmodStruct w sc q a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc q' a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) :=
    fun a polynomialRingsDef_692 ta ha => ⟨(H.abelian_heights_eq_lem_2442 a polynomialRingsDef_692 ta ha).1 Q h_step_hyp_20778 h_log_le_hyp_132, (H.abelian_heights_eq_lem_2442 a polynomialRingsDef_692 ta ha).2.1, (H.abelian_heights_eq_lem_2442 a polynomialRingsDef_692 ta ha).2.2⟩
  have mvpoly_poly_ideal_mem_lem_34 := convex_measure_eq_lem_3072 sp (combinatorics_graph_eq_lem_3096 h_eq_hyp_4306 (1 - lam))
  have core_arithmetic_eq_lem_19620 := convex_measure_prop_lem_740 submoduleDef_184 (convex_measure_prop_lem_772 tg' (1 - lam))
  have h_eq_hyp_5394 := sup p sp submoduleDef_184 hp
  have h_eq_hyp_1458 := sup _ (combinatorics_graph_eq_lem_3096 h_eq_hyp_4306 (1 - lam)) (convex_measure_prop_lem_772 tg' (1 - lam)) hf
  have h_eq_hyp_2654 := sup _ mvpoly_poly_ideal_mem_lem_34 core_arithmetic_eq_lem_19620 hu
  have h_eq_hyp_4832 := sup _ (combinatorics_graph_eq_lem_3096 mvpoly_poly_ideal_mem_lem_34 _) (convex_measure_prop_lem_772 core_arithmetic_eq_lem_19620 _) (core_arithmetic_ne_zero_lem_442 hp hf)
  have h_eq_hyp_4072 := sup _ (combinatorics_graph_eq_lem_3096 (convex_measure_eq_lem_3072 mvpoly_poly_ideal_mem_lem_34 sp) _) (convex_measure_prop_lem_772 (convex_measure_prop_lem_740 core_arithmetic_eq_lem_19620 submoduleDef_184) _) (core_arithmetic_ne_zero_lem_442 hu hp)
  have S_2 := sup _ (combinatorics_graph_eq_lem_3096 (convex_measure_eq_lem_3072 mvpoly_poly_ideal_mem_lem_34 (combinatorics_graph_eq_lem_3096 h_eq_hyp_4306 (1 - lam))) _)
    (convex_measure_prop_lem_772 (convex_measure_prop_lem_740 core_arithmetic_eq_lem_19620 (convex_measure_prop_lem_772 tg' (1 - lam))) _) (core_arithmetic_ne_zero_lem_442 hu hf)
  have h_eq_hyp_8460 := sup g sg tg hgtop
  have h_eq_hyp_2836 := sup _ (combinatorics_graph_eq_lem_3096 sg (1 - lam)) (convex_measure_prop_lem_772 tg (1 - lam)) hcg
  have h_eq_hyp_6410 := sup _ (combinatorics_graph_eq_lem_3096 (convex_measure_eq_lem_3072 sg (combinatorics_graph_eq_lem_3096 sg (1 - lam))) _)
    (convex_measure_prop_lem_772 (convex_measure_prop_lem_740 tg (convex_measure_prop_lem_772 tg (1 - lam))) _) (core_arithmetic_ne_zero_lem_442 hgtop hcg)
  have hA := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_82 h_step_hyp_4534 h_log_le_hyp_132 H.polynomial_rings_exists_lem_300 h_eq_hyp_5394.1.some h_eq_hyp_1458.1.some h_eq_hyp_2654.1.some h_eq_hyp_4832.1.some h_eq_hyp_4832.2.1.choose_spec
    h_eq_hyp_4072.1.some h_eq_hyp_4072.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec h_step_hyp_40630 h_step_hyp_7588 hζ₁ Y h_eq_hyp_98
  change dist (h_step_hyp_56660.Y Y ⊞₂ h_step_hyp_18402.Y Y) (ζ₁.Y Y) ≤ ConvexMeasureNs1482.tendstoDef sc 2 at hA
  have hS := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 (1 - lam) h_le_hyp_12938 h_log_le_hyp_132 H.polynomial_rings_exists_lem_300 h_eq_hyp_8460.1.some h_eq_hyp_2836.1.some h_eq_hyp_6410.1.some h_eq_hyp_6410.2.2.choose_spec hζ₂ h_step_hyp_26596 X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (h_step_hyp_2982.Y X') ≤ _ at hS
  have matrix_eq_lem_2602 : (h_step_hyp_56660.Y Y).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_56660.mean Y h_eq_hyp_98
  have coreArithmeticDef_2492 : (h_step_hyp_18402.Y Y).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_18402.mean Y h_eq_hyp_98
  have linear_recurrence_exists_lem_8 : (h_step_hyp_56660.Y Y ⊞₂ h_step_hyp_18402.Y Y).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, matrix_eq_lem_2602, coreArithmeticDef_2492, add_zero]
  have fa : ConvexMeasureConeNs2 Y (h_step_hyp_56660.Y Y) := h_step_hyp_56660.fix Y h_eq_hyp_98
  have fb : ConvexMeasureConeNs2 Y (h_step_hyp_18402.Y Y) := h_step_hyp_18402.fix Y h_eq_hyp_98
  have sum_exists_lem_330 : ConvexMeasureConeNs2 X' (h_step_hyp_2982.Y X') := h_step_hyp_2982.fix X' hX'
  have mF : (lam • IsMvpolyPolyIdealEqZeroPred12 W X').integrable_integral_eq_of_tendsto_lem = 0 := ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 lam X' hX'
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 X' (lam • IsMvpolyPolyIdealEqZeroPred12 W X') := ConvexMeasureNs1908.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) lam
  have e1 := (convex_measure_eq_lem_7626 (W := W) hYX (convex_measure_eq_lem_3976 matrix_eq_lem_2602) (convex_measure_eq_lem_3976 coreArithmeticDef_2492) (convex_measure_eq_lem_3976 linear_recurrence_exists_lem_8) fa fb IsArtinGaloisExistsPred252 sum_exists_lem_330).2.2
  have e2 := (convex_measure_eq_lem_3186 (W := W) hYX (convex_measure_eq_lem_3976 linear_recurrence_exists_lem_8) (ConvexMeasureNs1908.convex_measure_eq_lem_178 fa fb) sum_exists_lem_330 IsArtinGaloisExistsPred252).2
  have key : (h_step_hyp_56660.Y Y ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 W X') ⊞₂ (h_step_hyp_18402.Y Y ⊞₂ h_step_hyp_2982.Y X') =
      ((h_step_hyp_56660.Y Y ⊞₂ h_step_hyp_18402.Y Y) ⊞₂ h_step_hyp_2982.Y X') ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 W X' := by
    rw [e1, convex_measure_eq_lem_5090 (lam • IsMvpolyPolyIdealEqZeroPred12 W X') (h_step_hyp_2982.Y X'), e2]
  rw [key]
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864 _
  have h_ne_zero_hyp_1604 : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((h_step_hyp_56660.Y Y ⊞₂ h_step_hyp_18402.Y Y) ⊞₂ h_step_hyp_2982.Y X') := ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _
    _ ≤ dist (ζ₁.Y Y) (h_step_hyp_56660.Y Y ⊞₂ h_step_hyp_18402.Y Y) + dist ((1 - lam) • ζ₂.Y X') (h_step_hyp_2982.Y X') := convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * ConvexMeasureNs1482.tendstoDef sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * ConvexMeasureNs1482.tendstoDef sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h_ne_zero_hyp_1604) he0]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
