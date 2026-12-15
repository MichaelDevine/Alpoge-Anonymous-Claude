module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod194
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618SumEq394
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticAbs
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.CombinatoricsGraphNs152
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem card_le_of_log_prime_lem_14 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω)
    (P : Nat.Primes) (sum_eq_lem_636 : σ → ℝ≥0) (hsi : ∀ α, sum_eq_lem_636 α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := combinatorics_graph_eq_of_zmod_lem_82 (Ω := Ω) (v := v) (P : ℕ) hX
  have h_step_hyp_16344 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α)))) =
      coreArithmeticDef_1216 W (fun α => mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α))) sum_eq_lem_636 := rfl
  have hsq : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 W (fun α => mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α))) sum_eq_lem_636) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have h_le_hyp_120 : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α))) ≤ T := by
      refine (log_card_sum_le_lem_20 (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast h_le_hyp_120
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have val_fld_2864 : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ sum_eq_lem_636 α := (sum_eq_lem_636 α).2
    have hs1 : (sum_eq_lem_636 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (sum_eq_lem_636 α : ℝ) * sum_eq_lem_636 α ≤ 1 := by nlinarith
    nlinarith
  rw [h_step_hyp_16344]
  exact Real.le_sqrt_of_sq_le hsq

theorem combinatorics_graph_prop_of_log_prime_lem_10 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod (P : ℕ)} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (sum_eq_lem_636 : σ → ℝ≥0)
    (hsi : ∀ α, sum_eq_lem_636 α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_le_hyp_10768 : τ ≤ 1 / 4) (k : Fin n) (g : ↥convexMeasureDef_312)
    (hg : (∀ α, convex_measure_eq_lem_1760 g (X α) = mvpolyPolyDef_12 (X α) fun ω => ((ConvexMeasureNs1494 ω k α).val : ℤ)) ∧ convex_measure_eq_lem_1760 g ConvexMeasureNs1494 = ConvexMeasureNs1494) :
    dist (g • core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α))))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494 (.inl (k, α)))
        (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494 (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * coreArithmeticDef_620 (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_det_hyp_82, h_le_hyp_8298, h_step_hyp_48880⟩ := convex_measure_iff_lem_102.mp h_le_hyp_4652
  obtain ⟨h_step_hyp_5936, hXI⟩ := convex_measure_iff_lem_316.mp h_det_hyp_82
  set MatrixLinearNs2518 : σ → towerBound → ℤ := fun α ω => ((ConvexMeasureNs1494 ω k α).val : ℤ) with h_step_hyp_8462
  set Z : ∀ α, towerBound → ZMod (P : ℕ) × ZMod (v α) := fun α => mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))))
    (zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))) with IsConvexMeasureExistsPred82
  set Z' : ∀ α, towerBound → ZMod (P : ℕ) × ZMod (v α) := fun α => mvpoly_poly_eq_lem_28 (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494 (.inl (k, α)))
    (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494 (.inr α)) with hZ'
  have h_le_hyp_2164 := combinatorics_graph_eq_of_zmod_lem_54 h_le_hyp_4652
  have h_step_hyp_5958 : CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (Z α) (Z' α) := by
    refine CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_le_hyp_2164 fun α => ?_
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : ConvexMeasureNs1494 ω k α = ConvexMeasureNs1494 ω' k α := congrFun h2 k
    simp only [IsConvexMeasureExistsPred82, hZ', h_step_hyp_8462, mvpoly_poly_eq_lem_28, absZmodDef_40, mvpolyPolyDef_12, matrixLinearDef_666, core_arithmetic_iff_lem_206, zmodZmodDef_194, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (h_step_hyp_5958.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (h_step_hyp_5958.1 α).comp Prod.snd
  have h_step_hyp_15664 : g • (core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α)))) =
      coreArithmeticDef_1216 W Z sum_eq_lem_636 := by
    rw [abs_eq_lem_178]
    unfold coreArithmeticDef_1216
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, convex_measure_eq_lem_5350 g ((combinatorics_graph_eq_of_zmod_lem_82 (Ω := Ω) (v := v) (P : ℕ) h_det_hyp_82).1 α)]
    congr 2
    show mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 g (X α)))) (zmodZmodDef_194 (Ω α) (v α) (convex_measure_eq_lem_1760 g (X α))) = _
    rw [hg.1 α]
  rw [h_step_hyp_15664]
  have hd := sum_le_lem_38 W hK h_step_hyp_5958 hL hL' sum_eq_lem_636
  have h_le_hyp_120 : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have h_step_hyp_61992 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero h_step_hyp_61992⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (IsMvpolyPolyIdealEqZeroPred12 W (Z α)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' α)) ≤ 2 * coreArithmeticDef_620 (2 * τ) T := by
    intro α
    have h_step_hyp_26658 : Indep (X α) (MatrixLinearNs2518 α) :=
      Indep.mono h_step_hyp_48880 (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [h_step_hyp_8462, h])
    have hB := zmod_ne_lem_78 (P := (P : ℕ)) (h_step_hyp_5936 α) (MatrixLinearNs2518 := MatrixLinearNs2518 α)
      (fun ω => ⟨by positivity, by simp only [h_step_hyp_8462]; exact_mod_cast (ConvexMeasureNs1494 ω k α).val_lt⟩)
    have hC := zmod_ne_lem_26 (hq α) (h_step_hyp_5936 α) h_step_hyp_26658 (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [h_step_hyp_8462]; exact_mod_cast (ConvexMeasureNs1494 ω k α).val_lt⟩)
    have hpr : card_abs_prod_le_lem (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [IsConvexMeasureExistsPred82, hZ', mvpoly_poly_eq_lem_28, absZmodDef_40, zmodZmodDef_194, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [h_step_hyp_8462]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (h_le_hyp_120 α).2 (h_le_hyp_120 α).1
        linarith [hτ α]
    have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have h_val_hyp_248 : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (h_le_hyp_120 α).2
          have h_step_hyp_61992 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_step_hyp_61992
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact convex_measure_le_of_log_card_lem_4 W (hL α) (hL' α) hpr (by linarith) diff_on_diff_exists_lem_8
  have hφ : 0 ≤ 2 * coreArithmeticDef_620 (2 * τ) T := by unfold coreArithmeticDef_620; positivity
  have hsq : dist (coreArithmeticDef_1216 W Z sum_eq_lem_636) (coreArithmeticDef_1216 W Z' sum_eq_lem_636) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * coreArithmeticDef_620 (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * coreArithmeticDef_620 (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * coreArithmeticDef_620 (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ sum_eq_lem_636 α := (sum_eq_lem_636 α).2
    have hs1 : (sum_eq_lem_636 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have core_arithmetic_exists_lem_828 := dist_nonneg (x := IsMvpolyPolyIdealEqZeroPred12 W (Z α)) (y := IsMvpolyPolyIdealEqZeroPred12 W (Z' α))
    have h2 : dist (IsMvpolyPolyIdealEqZeroPred12 W (Z α)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' α)) ^ 2 ≤ (2 * coreArithmeticDef_620 (2 * τ) T) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 (hper α) 2
    have : (sum_eq_lem_636 α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (IsMvpolyPolyIdealEqZeroPred12 W (Z α)) (IsMvpolyPolyIdealEqZeroPred12 W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (coreArithmeticDef_1216 W Z sum_eq_lem_636) (coreArithmeticDef_1216 W Z' sum_eq_lem_636) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem combinatorics_graph_eq_of_zmod_lem (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)}
    {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494))
    (sum_eq_lem_636 : σ → ℝ≥0) (hsi : ∀ α, sum_eq_lem_636 α ≤ 1) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin n => core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inl (k, α)))
        (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inr α)))) ⊞₂
      coreArithmeticDef_1216 W (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) (Sum.elim (fun p => 1 - sum_eq_lem_636 p.2) fun α => (n : ℝ≥0) * (1 - sum_eq_lem_636 α)) =
      coreArithmeticDef_1216 W (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := combinatorics_graph_prop_of_zmod_lem_42 hq h_le_hyp_4652
  have hL := hI.1
  have h_step_hyp_18170 : ∀ k α, sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inl (k, α))) (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inr α))) =
      coreArithmeticDef_1216 W (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) (sum_eq_lem_636 α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [core_arithmetic_eq_lem_22204 W hI hL (by simp), convex_measure_eq_lem_4372]
  simp_rw [h_step_hyp_18170, sum_mem_lem_1466 W hK hI hL, ← core_arithmetic_eq_lem_20712 W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem log_sum_eq_of_zmod_lem (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)}
    {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) :
    norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 W (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := combinatorics_graph_prop_of_zmod_lem_42 hq h_le_hyp_4652
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (absZmodDef_40 P n Ω v X ConvexMeasureNs1494 (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end AnalyticZeroFree.CombinatoricsGraphNs152
