module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs2062

variable {L : Type*} [CoreArithmeticExtendNs4 L]

structure ConvexMeasureNs1750 (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem ConvexMeasureExactNs.convex_measure_eq_lem_368 {z : FilteredRingGrading L} {R : ℝ} (hz : ConvexMeasureExactNs z R) (hR : 0 ≤ R) :
    ConvexMeasureNs1750 R fun V => tensorLiouvilleDef_126 z (propIndicator V) where
  bot := by rw [convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_128]
  abs_le := fun {V W} hVW => by
    have hi := integrable_eq_lem_118 z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := ConvexMeasureNs2062.convex_measure_le_lem_2072 (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left _ hVW)), by linarith⟩
    have h_eq_hyp_1778 : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) h_eq_hyp_1778 fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) h_eq_hyp_1778 ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.sum_mem_lem_1380 hR, hz.sum_mem_lem_1380 hR, abs_le]
    constructor <;> nlinarith

namespace ConvexMeasureNs1750
variable {R : ℝ} {g : L → ℝ}

theorem abs_le_lem_660 (hg : ConvexMeasureNs1750 R g) (V W : L) : |g V - g W| ≤ R * convexMeasureDef_34 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [ConvexMeasureNs2062.convexMeasureDef_34, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def defect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem convex_measure_le_lem_300 (hg : ConvexMeasureNs1750 R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    defect R g V S ≤ defect R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [defect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem convex_measure_le_lem_3040 (hg : ConvexMeasureNs1750 R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    defect R g V T ≤ defect R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [defect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem sum_exists_lem_178 (hg : ConvexMeasureNs1750 R g) (V : L) : defect R g V ⊥ = 0 := by
  simp [defect, hg.bot, CoreArithmeticExtendNs4.val_bot]

private theorem sum_exists_lem_164 (hg : ConvexMeasureNs1750 R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * defect R g V ⊤ ≤ ∑ i, w i * defect R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((convex_measure_le_lem_3040 hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (sum_exists_lem_178 hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ defect R g V (S i) := fun i h =>
      (sum_exists_lem_178 hg _).ge.trans (convex_measure_le_lem_300 hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3040 hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (convex_measure_le_lem_3040 hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : ConvexMeasureNs1750 R g) (hR : 0 ≤ R) (hm : mass_2 L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : FilteredRingGrading L)
    (hx : ∀ z, tensorLiouvilleDef_126 z x = ∑ i, w i * tensorLiouvilleDef_126 z (propIndicator (S i)) - c * z.integrable_integral_eq_of_tendsto_lem) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * norm_integral_eq_of_measurable_lem x := by
  obtain ⟨V, -, hV⟩ := sum_exists_lem_164 hg n S hS w c
  have e : ∑ i, (w i : ℝ) * defect R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [defect]; ring
  have cs : ∀ T : L, |tensorLiouvilleDef_126 (propIndicator T) x| ≤ norm_integral_eq_of_measurable_lem x := fun T => by
    have := integral_eq_lem_300 T ▸ (CoreArithmeticExtendNs4.convex_measure_le_lem_156 T).trans hm.le
    exact (abs_le_lem_606 _ _).trans
      (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 x) (by nlinarith [convex_measure_eq_zero_lem_728 (propIndicator T)]))
  have hV' := hx (propIndicator V)
  have hT := hx (propIndicator ⊤)
  simp only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [defect, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (tensorLiouvilleDef_126 (propIndicator V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (tensorLiouvilleDef_126 (propIndicator ⊤) x) |>.trans (cs ⊤)) hR]

theorem convex_measure_prop_lem_858 (hg : ConvexMeasureNs1750 R g) {h : FilteredRingGrading L} (htop : g ⊤ ≤ tensorLiouvilleDef_126 (propIndicator ⊤) h)
    (core_arithmetic_exists_lem_630 : ∀ a, tensorLiouvilleDef_126 (propIndicator (h.step a)) h ≤ g (h.step a)) : ConvexMeasureExactNs h R := by
  refine ⟨?_, fun a ha => CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_).ge
    have h₁ := convex_measure_le_lem_2594 h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = mass_2 L from rfl] at h₂
    nlinarith [core_arithmetic_exists_lem_630 b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CoreArithmeticExtendNs4.val_bot] at h₁
    nlinarith [abs_le_lem_892 h a, core_arithmetic_exists_lem_630 a, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (h.step a)]

end ConvexMeasureNs1750

end PlacedTensorLiouville.MatrixLinearNs370
