module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart32
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEq248
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
section Exact
variable {L : Type*} [CoreArithmeticExtendNs4 L]
private theorem abs_iff_lem_70 {z : FilteredRingGrading L} {R : ℝ} : ConvexMeasureExactNs z R ↔ z.ConvexMeasureNs78 R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem abs_le_lem_914 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem exp_le_lem_518 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_368 (c : ℕ)
    (h_le_hyp_4588 : 4 * c + 1 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (a : ℝ≥0), ConvexMeasureExactNs2 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * norm_integral_eq_of_measurable_lem x ≤ a → dist x (x.convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_28,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (4 * c) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288] with s h_log_le_hyp_1168 ⟨ht, hl, matrix_eq_zero_lem_168⟩ h_mem_hyp_1720 ⟨_, _, convexMeasureDef_126, _⟩ L _ x a hx ha hσ
  clear h_le_hyp_4588
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by positivity
    have zero : x = 0 := convex_measure_iff_lem_82.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (convex_measure_eq_zero_lem_728 x))
    have range : ConvexMeasureExactNs x (0 : ℝ≥0) := zero ▸ ⟨FilteredRingGrading.convex_measure_lt_lem_302 (by simp), fun _ => FilteredRingGrading.convex_measure_le_lem_886⟩
    rw [range.convex_measure_le_lem_2782, dist_self]
    exact (convexMeasureDef_126 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (convexMeasureDef_126 c).le two_ne_zero).1 ?_
  calc dist x (x.convex_measure_le_lem_8 a) ^ 2 ≤ a ^ 2 * (2 * ⌈(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌉₊ * norm_integral_eq_of_measurable_lem x ^ 2 / a ^ 2) ^ ⌈(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌉₊ :=
        hx.convex_measure_le_lem_1708 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by
        gcongr
        exact exp_le_lem_518 ht pos (convex_measure_eq_zero_lem_728 x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ h_lt_hyp_1466 ((Real.log_le_iff_le_exp h_lt_hyp_1466).1 h_log_le_hyp_1168)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using h_mem_hyp_1720
    _ = s.convexMeasureDef_126 c ^ 2 := by rw [Sc.convexMeasureDef_126, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
end Model
end PlacedTensorLiouville.MatrixLinearNs370
