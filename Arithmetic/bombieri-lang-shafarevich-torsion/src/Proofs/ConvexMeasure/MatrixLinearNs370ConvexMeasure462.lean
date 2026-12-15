module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart11
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
namespace ConvexMeasureNs894
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (Λ : ConvexMeasureNs412 K)

def convexMeasureDef_462 (f : ℕ) (x : CoreArithmeticNs2402 M) : CoreArithmeticNs2402 M := (Λ.Q f)⁻¹ • convex_measure_eq_lem_3002 (f * Λ.q ^ f) (Λ.Q f • x)

theorem convex_measure_le_lem_3772 (f : ℕ) (x : CoreArithmeticNs2402 M) : Λ.Q f • convexMeasureDef_462 Λ f x = convex_measure_eq_lem_3002 (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [convexMeasureDef_462, ← mul_smul, mul_inv_cancel₀ (Λ.core_arithmetic_le_lem_6550 f).ne', one_smul]

theorem convex_measure_le_lem_496 (f : ℕ) (x : CoreArithmeticNs2402 M) : dist (convexMeasureDef_462 Λ f x) x ≤ √M.mass_2 / Λ.Q f + dist (x.convex_measure_le_lem_8 f) x := by
  have Q := (Λ.core_arithmetic_le_lem_6550 f).ne'
  have clip : (Λ.Q f • x).convex_measure_le_lem_8 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.convex_measure_le_lem_8 f := by
    rw [← FilteredRingGrading.convex_measure_lt_lem_384 Q, ConvexMeasureNs412.Q, Nat.cast_mul, mul_comm]
  have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (Λ.Q f • x.convex_measure_le_lem_8 f)
  refine (dist_triangle _ (x.convex_measure_le_lem_8 f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.core_arithmetic_le_lem_6550 f)), ← CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_le_lem_3772, convex_measure_eq_lem_3002, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendsto_eq_lem_188 (hq : 1 < Λ.q) (x : CoreArithmeticNs2402 M) : Tendsto (convexMeasureDef_462 Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [ConvexMeasureNs412.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((FilteredRingGrading.tendsto_abs_integral_eq_lem x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (convex_measure_le_lem_496 Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.mass_2).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M)

def matrix_linear_exists_lem_20 (f : ℕ) : ConvexMeasureNs1422 Λ M := (Λ.Q f)⁻¹ • (IsInjInjEqZeroPred Λ N z f).matrixLinearDef_38.convexMeasureDef_74 Λ f

theorem convex_measure_eq_lem_6056 (f : ℕ) (s : OnePoint K) : (matrix_linear_exists_lem_20 Λ N z f).convex_measure_eq_lem_120 s = primeDef_116 Λ N z s f := by
  rw [matrix_linear_exists_lem_20, ConvexMeasureNs1422.convex_measure_le_lem_1786, CoreArithmeticNs2430.convex_measure_eq_lem_1782, primeDef_116]

theorem convex_measure_eq_lem_3632 (f : ℕ) : ConvexMeasureNs1422.ConvexMeasureNs996 N (fun v => convexMeasureDef_462 Λ f (z v)) (matrix_linear_exists_lem_20 Λ N z f) := by
  classical
  refine ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_prop_lem_366 f ?_
  have e : Λ.Q f • ConvexMeasureNs1422.convexMeasureDef_12^[f] (matrix_linear_exists_lem_20 Λ N z f) = (IsInjInjEqZeroPred Λ N z f).matrixLinearDef_38.convexMeasureDef_74 Λ 0 := ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by
    rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, ConvexMeasureNs2026.ConvexMeasureNs894.abs_eq_lem_1376, convex_measure_eq_lem_6056, primeDef_116, ← mul_smul, mul_inv_cancel₀ (Λ.core_arithmetic_le_lem_6550 f).ne', one_smul,
      Λ.abs_eq_lem_716, CoreArithmeticNs2430.convex_measure_eq_lem_1782, Λ.matrix_linear_lt_lem_8]
  rw [e]
  refine Data2.convex_measure_lt_lem_356 _ Λ _ _ (fun v => ((N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin.symm v).1) (fun v => ⟨fun core_arithmetic_eq_lem_15176 => ?_, ?_⟩)
    (fun v => (matrix_linear_iff_lem_114 _ _).2 rfl) fun v => (convex_measure_le_lem_3772 ..).symm
  · exact ⟨(N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem abs_eq_lem_240 (c : CoreArithmeticNs2430 M) (s : OnePoint K) : c.convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 s)) = c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  rcases matrix_linear_iff_lem_802 s with e | e
  · rw [e]
  · refine FilteredRingGrading.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).convex_measure_le_lem_1786 _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem convex_measure_prop_lem_30 {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (IsInjInjEqZeroPred Λ N z f).MatrixLinearNs2764 (matrixMatrixDef_62 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s))) := by
  classical
  have off : (IsInjInjEqZeroPred Λ N z f).MatrixLinearNs2764 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s)) := ⟨convex_measure_ne_zero_lem_80 _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin.symm v).2
    exact ConvexMeasureNs2026.ConvexMeasureNs894.inj_eq_lem_326 f (e.trans ((matrix_linear_iff_lem_114 _ _).1 h)) ▸ hw⟩
  rcases matrix_linear_iff_lem_802 (Λ.matrix_linear_exists_of_poly_lem f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem convex_measure_le_of_card_lem_12 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : CoreArithmeticNs2430 M) :
    tensorLiouvilleDef_126 (matrix_linear_exists_lem_20 Λ N z f) (c.convexMeasureDef_74 Λ f) / ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (ξ⁻¹ • primeDef_116 Λ N z s f) (c.convexMeasureDef_74 Λ f) := by
  classical
  have card : (N.image (Λ.matrix_linear_exists_of_poly_lem f)).card = N.card := Finset.card_image_of_injective N (ConvexMeasureNs2026.ConvexMeasureNs894.inj_eq_lem_326 f)
  have matrix_linear_le_lem_368 := convex_measure_le_lem_840 (IsInjInjEqZeroPred Λ N z f) (by convert card ▸ h2) (by rw [det_ne_zero_lem_108]; exact one_ne_zero)
    (convex_measure_prop_lem_30 Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [abs_eq_lem_240] at matrix_linear_le_lem_368
  rw [matrix_linear_exists_lem_20, convex_measure_eq_lem_1146, CoreArithmeticNs2430.convex_measure_eq_lem_408, CoreArithmeticNs2430.convex_measure_eq_lem_1866, primeDef_116, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.core_arithmetic_le_lem_6550 f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right matrix_linear_le_lem_368 (Λ.Q f).coe_nonneg

theorem tendsto_exists_lem_54 (η : ConvexMeasureNs1422 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → CoreArithmeticNs2430 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).convexMeasureDef_74 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ sum_ne_zero_of_abs_lem _ using fun n : ℕ => η.log_eventually_lem_42 η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (sum_ne_zero_of_abs_lem n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem convex_measure_le_of_tendsto_card_lem {h : ConvexMeasureNs1422 Λ M} (hh : Tendsto (matrix_linear_exists_lem_20 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : CoreArithmeticNs2402 M} (hx : Tendsto (primeDef_116 Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : ConvexMeasureNs1422 Λ M) : tensorLiouvilleDef_126 h η / ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendsto_exists_lem_54 Λ η
  have convexMeasureDef_462 : Tendsto (fun n => ξ⁻¹ • primeDef_116 Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × CoreArithmeticNs2402 M => p.1 • p.2) (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((ConvexMeasureNs2026.ConvexMeasureNs894.tendsto_eq_lem_540 (hh.comp hf) hc).div_const _) (ConvexMeasureNs2026.ConvexMeasureNs894.tendsto_eq_lem_384 s convexMeasureDef_462 hc)
    fun n => convex_measure_le_of_card_lem_12 Λ N z h2 hs hξ h0 (f n) (c n)

end ConvexMeasureNs894
end PlacedTensorLiouville.MatrixLinearNs370
