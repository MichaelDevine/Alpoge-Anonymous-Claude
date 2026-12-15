module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228
public import Proofs.ConvexMeasure.CoreArithmeticNs3406ConvexMeasureLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

namespace CoreArithmeticNs3406

theorem convex_measure_le_lem_1312 {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ IsCoreArithmeticIffPred82 γ om i := by
  unfold IsCoreArithmeticIffPred82
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem convex_measure_le_lem_2658 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : convexMeasureDef_146 e om i ≤ convexMeasureDef_308 γ e om i := by
  have h := convex_measure_le_lem_1312 (γ := γ) hom i
  unfold convexMeasureDef_146 convexMeasureDef_308
  exact max_le_max (by linarith) le_rfl

theorem convex_measure_le_lem_3390 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : convexMeasureDef_308 γ e om (i + 1) ≤ convexMeasureDef_308 γ e om i := by
  have h1 : IsCoreArithmeticIffPred82 γ om (i + 1) = om i := by simp [IsCoreArithmeticIffPred82]
  have h := convex_measure_le_lem_1312 (γ := γ) hom i
  unfold convexMeasureDef_308
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem convex_measure_le_lem_3008 {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : convexMeasureDef_146 e om (i + 1) ≤ convexMeasureDef_146 e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold convexMeasureDef_146
  exact max_le_max (by linarith) le_rfl

theorem convex_measure_eq_zero_lem_424 {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : convexMeasureDef_308 γ e om i = 0 := by
  have h1 : IsCoreArithmeticIffPred82 γ om i = 0 := by
    have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := by omega
    simp only [IsCoreArithmeticIffPred82, matrix_linear_eq_zero_lem_1390, ↓reduceIte]
    exact hz _ (by omega)
  unfold convexMeasureDef_308
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem convex_measure_eq_zero_lem_572 {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : convexMeasureDef_146 e om i = 0 := by
  unfold convexMeasureDef_146
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem core_arithmetic_le_lem_2502 {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (val_fld_5594 : 0 ≤ C) (i : ℕ) :
    convexMeasureDef_308 γ e om i ≤ C + 1 := by
  have hp : IsCoreArithmeticIffPred82 γ om i ≤ C + 1 := by
    unfold IsCoreArithmeticIffPred82
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold convexMeasureDef_308
  exact max_le (by linarith) (by linarith)

theorem core_arithmetic_le_lem_4398 {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (val_fld_5594 : 0 ≤ C) (i : ℕ) :
    convexMeasureDef_146 e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold convexMeasureDef_146
  exact max_le (by linarith) (by linarith)

theorem convex_measure_eq_zero_lem_38 (γ e : ℝ) (N : ℕ) : card_exists_lem_2 γ e (N + 1) = matrixLinearDef_20 γ e (card_exists_lem_2 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem convex_measure_eq_zero_lem_230 {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → card_exists_lem_2 γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : card_exists_lem_2 γ e (r + 1) i = 0 := by
  rw [convex_measure_eq_zero_lem_38]
  unfold matrixLinearDef_20
  rw [convex_measure_eq_zero_lem_424 he hz hi, convex_measure_eq_zero_lem_572 he hz (by omega)]
  norm_num

end CoreArithmeticNs3406

theorem convex_measure_eq_lem_4648 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((card_exists_lem_2 γ e N i μ : ℝ≥0) : ℝ) = CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N i :=
  Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)

theorem convex_measure_eq_lem_7692 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((card_exists_lem_2 γ e N j μ : ℝ≥0) : ℝ)) = CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N := by
  funext j
  exact convex_measure_eq_lem_4648 γ e N j μ

theorem convex_measure_eq_lem_6646 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    convexMeasureDef_308 γ e (card_exists_lem_2 γ e N) = fun i μ => (CoreArithmeticNs3406.convexMeasureDef_308 (γ μ) e (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (CoreArithmeticNs3406.convexMeasureDef_308 (γ μ) e (fun j => ((card_exists_lem_2 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [convex_measure_eq_lem_7692]

theorem convex_measure_eq_lem_4218 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    convexMeasureDef_146 e (card_exists_lem_2 γ e N) = fun i μ => (CoreArithmeticNs3406.convexMeasureDef_146 e (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (CoreArithmeticNs3406.convexMeasureDef_146 e (fun j => ((card_exists_lem_2 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [convex_measure_eq_lem_7692]

theorem convex_measure_eq_lem_2642 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((convexMeasureDef_308 γ e (card_exists_lem_2 γ e N) i μ : ℝ≥0) : ℝ) = CoreArithmeticNs3406.convexMeasureDef_308 (γ μ) e (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N) i := by
  rw [convex_measure_eq_lem_6646]
  exact Real.coe_toNNReal _ (by unfold CoreArithmeticNs3406.convexMeasureDef_308; exact le_max_right _ _)

theorem convex_measure_eq_lem_4308 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((convexMeasureDef_146 e (card_exists_lem_2 γ e N) i μ : ℝ≥0) : ℝ) = CoreArithmeticNs3406.convexMeasureDef_146 e (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N) i := by
  rw [convex_measure_eq_lem_4218]
  exact Real.coe_toNNReal _ (by unfold CoreArithmeticNs3406.convexMeasureDef_146; exact le_max_right _ _)

theorem convex_measure_eq_lem_3590 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (convexMeasureDef_308 γ e (card_exists_lem_2 γ e N) i μ + convexMeasureDef_146 e (card_exists_lem_2 γ e N) i μ) / 2) = card_exists_lem_2 γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, convex_measure_eq_lem_2642, convex_measure_eq_lem_4308, convex_measure_eq_lem_4648, CoreArithmeticNs3406.convex_measure_eq_zero_lem_38]
  simp [CoreArithmeticNs3406.matrixLinearDef_20]

theorem convex_measure_eq_zero_lem_788 (γ : ℝ → ℝ) (e : ℝ) : card_exists_lem_2 γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem convex_measure_le_lem_3876 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    convexMeasureDef_146 e (card_exists_lem_2 γ e N) ≤ convexMeasureDef_308 γ e (card_exists_lem_2 γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, convex_measure_eq_lem_2642, convex_measure_eq_lem_4308]
  exact CoreArithmeticNs3406.convex_measure_le_lem_2658 (CoreArithmeticNs3406.convex_measure_le_lem_1464 he N) i

theorem convex_measure_eq_of_measurable_lem_124 {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    ConvexMeasureNs1910 n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem measurable_eq_lem_136 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => CoreArithmeticNs3406.convexMeasureDef_308 (γ μ) e (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N) i := by
  have hr := fun j => CoreArithmeticNs3406.measurable_eq_lem_224 hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [CoreArithmeticNs3406.convexMeasureDef_308, CoreArithmeticNs3406.IsCoreArithmeticIffPred82, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [CoreArithmeticNs3406.convexMeasureDef_308, CoreArithmeticNs3406.IsCoreArithmeticIffPred82, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem measurable_eq_lem_230 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => CoreArithmeticNs3406.convexMeasureDef_146 e (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N) i := by
  have hr := fun j => CoreArithmeticNs3406.measurable_eq_lem_224 hγ e N j
  simp only [CoreArithmeticNs3406.convexMeasureDef_146]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem convex_measure_eq_zero_lem_404 {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, card_exists_lem_2 γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e r j = 0 := by
  intro j hj
  rw [← convex_measure_eq_lem_4648, hz j hj μ, NNReal.coe_zero]

theorem convex_measure_prop_of_measurable_lem_110 {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, card_exists_lem_2 γ e r i μ = 0) : ConvexMeasureNs1910 n (convexMeasureDef_308 γ e (card_exists_lem_2 γ e r)) := by
  rw [convex_measure_eq_lem_6646]
  exact convex_measure_eq_of_measurable_lem_124 (C := r / 4 + 1) (fun i => measurable_eq_lem_136 h_step_hyp_26646 e r i)
    (fun i μ => CoreArithmeticNs3406.core_arithmetic_le_lem_2502 (fun j => CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => CoreArithmeticNs3406.convex_measure_le_lem_3390 (CoreArithmeticNs3406.convex_measure_le_lem_1464 he r) i)
    (fun μ i hi => CoreArithmeticNs3406.convex_measure_eq_zero_lem_424 he (convex_measure_eq_zero_lem_404 hz μ) (by omega))

theorem convex_measure_prop_of_measurable_lem_82 {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, card_exists_lem_2 γ e r i μ = 0) : ConvexMeasureNs1910 n (convexMeasureDef_146 e (card_exists_lem_2 γ e r)) := by
  rw [convex_measure_eq_lem_4218]
  exact convex_measure_eq_of_measurable_lem_124 (C := r / 4 + 1) (fun i => measurable_eq_lem_230 h_step_hyp_26646 e r i)
    (fun i μ => CoreArithmeticNs3406.core_arithmetic_le_lem_4398 (fun j => CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he r j) he (by positivity) i)
    (fun μ i => CoreArithmeticNs3406.convex_measure_le_lem_3008 (CoreArithmeticNs3406.convex_measure_le_lem_1464 he r) i)
    (fun μ i hi => CoreArithmeticNs3406.convex_measure_eq_zero_lem_572 he (convex_measure_eq_zero_lem_404 hz μ) (by omega))

theorem convex_measure_prop_of_measurable_lem_64 {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N j = 0) : ConvexMeasureNs1910 n (card_exists_lem_2 γ e N) :=
  convex_measure_eq_of_measurable_lem_124 (C := N / 4) (fun i => CoreArithmeticNs3406.measurable_eq_lem_224 h_step_hyp_26646 e N i)
    (fun i μ => CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he N i)
    (fun μ i => CoreArithmeticNs3406.convex_measure_le_lem_1464 he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem convex_measure_eq_zero_lem_1092 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, card_exists_lem_2 γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact CoreArithmeticNs3406.convex_measure_eq_zero_lem_230 he (convex_measure_eq_zero_lem_404 (hz r (by omega)) μ) hj

end AnalyticZeroFree
