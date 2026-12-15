module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart6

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

theorem ConvexMeasureExactNs.convex_measure_eq_lem_368 {z : FilteredRingGrading L} {R : ℝ} (hz : ConvexMeasureExactNs z R) (hR : 0 ≤ R) : ConvexMeasureNs1750 R fun V => tensorLiouvilleDef_126 z (propIndicator V) where
  bot := by simp [hz.sum_mem_lem_1380 hR, CoreArithmeticExtendNs4.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (integrable_eq_lem_118 z W (-R) R).sub (integrable_eq_lem_118 z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => core_arithmetic_le_lem_1416 (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (integrable_eq_lem_118 z W _ _)
      (integrable_eq_lem_118 z V _ _)] at h₁ h₂
    rw [hz.sum_mem_lem_1380 hR, hz.sum_mem_lem_1380 hR, abs_le]
    constructor <;> linarith

namespace ConvexMeasureNs1750
variable {R : ℝ} {g : L → ℝ}

theorem abs_le_lem_660 (hg : ConvexMeasureNs1750 R g) (V W : L) : |g V - g W| ≤ R * convexMeasureDef_34 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [core_arithmetic_eq_lem_2424, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def defect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem convex_measure_le_lem_300 (hg : ConvexMeasureNs1750 R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    defect R g V S ≤ defect R g V T := by
  rw [defect, defect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem convex_measure_le_lem_3040 (hg : ConvexMeasureNs1750 R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    defect R g V T ≤ defect R g V S := by
  rw [defect, defect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem sum_exists_lem_178 (hg : ConvexMeasureNs1750 R g) (V : L) : defect R g V ⊥ = 0 := by
  simp [defect, hg.bot, CoreArithmeticExtendNs4.val_bot]

private theorem sum_exists_lem_164 (hg : ConvexMeasureNs1750 R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * defect R g V ⊤ ≤ ∑ i, w i * defect R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, artin_galois_exists_of_submodule_matrix_lem⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => artin_galois_exists_of_submodule_matrix_lem m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ defect R g (S k) (S i) := fun i hi =>
      (hg.sum_exists_lem_178 (S k)).ge.trans (hg.convex_measure_le_lem_300 bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → defect R g (S k) ⊤ ≤ defect R g (S k) (S i) := fun i hi =>
      hg.convex_measure_le_lem_3040 le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * defect R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * defect R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : defect R g ⊥ ⊤ ≤ 0 := (hg.convex_measure_le_lem_3040 le_top le_rfl).trans (hg.sum_exists_lem_178 ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.convex_measure_le_lem_3040 le_top bot_le) (w i).coe_nonneg

theorem bound (hg : ConvexMeasureNs1750 R g) (hR : 0 ≤ R) (hm : mass_2 L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : FilteredRingGrading L) (hx : ∀ z, tensorLiouvilleDef_126 z x = ∑ i, w i * tensorLiouvilleDef_126 z (propIndicator (S i)) - c * z.integrable_integral_eq_of_tendsto_lem) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * norm_integral_eq_of_measurable_lem x := by
  obtain ⟨V, hV⟩ := hg.sum_exists_lem_164 hS w c
  have IsMvpolyPolyCardExistsPred10 : ∀ U : L, |tensorLiouvilleDef_126 (propIndicator U) x| ≤ norm_integral_eq_of_measurable_lem x := fun U => by
    refine (abs_le_lem_606 _ _).trans (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 x) ?_)
    rw [← sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _), integral_eq_lem_300, ← hm]
    exact convex_measure_le_lem_156 U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (IsMvpolyPolyCardExistsPred10 V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (IsMvpolyPolyCardExistsPred10 ⊤)).1 hR
  simp only [hx, convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [defect, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem convex_measure_prop_lem_858 (hg : ConvexMeasureNs1750 R g) {h : FilteredRingGrading L} (htop : g ⊤ ≤ tensorLiouvilleDef_126 (propIndicator ⊤) h)
    (core_arithmetic_exists_lem_630 : ∀ a, tensorLiouvilleDef_126 (propIndicator (h.step a)) h ≤ g (h.step a)) : ConvexMeasureExactNs h R := by
  refine ⟨?_, fun a ha => CoreArithmeticExtendNs4.core_arithmetic_le_lem_3648 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (CoreArithmeticExtendNs4.core_arithmetic_eq_lem_6356 ?_).ge
    have h₁ := convex_measure_le_lem_2594 h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (mass_2 L - val (h.step a)) := by
      rw [mass_2] at *
      linarith [core_arithmetic_exists_lem_630 a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := abs_le_lem_892 h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CoreArithmeticExtendNs4.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [core_arithmetic_exists_lem_630 a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end ConvexMeasureNs1750

end PlacedTensorLiouville.MatrixLinearNs370
