module
public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExists
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure1458
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs3222CoreArithmeticEq
public import Proofs.CoreArithmetic.BaseArtinGaloisExists
public import Proofs.CoreArithmetic.BaseHeight2Part2
public import Proofs.CoreArithmetic.BaseLogLeAbs
public import Proofs.CoreArithmetic.BaseSqrtLeAbs
public import Proofs.CoreArithmetic.BaseSqrtAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

def IsAbsExistsPred16 (matrixDef_390 : ℕ) (CombinatoricsGraphNs366 C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|CombinatoricsGraphNs366| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + matrixDef_390 + 100

set_option maxHeartbeats 800000 in
theorem exp_card_le_lem_10 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν h_step_hyp_550 U δ δ₁ : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r)) → CombinatoricsGraphNs h η β r k₀ →
    (convexMeasureDef_68 β r : ℝ) ≤ h_step_hyp_47426 → 1 / β ≤ h_step_hyp_47426 → Real.exp (-(k₀ * η)) ≤ h_step_hyp_47426 →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) h_step_hyp_58240 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ h_step_hyp_47426 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * h_step_hyp_550 → h_step_hyp_550 ≤ Θ →
    e' + 3 * convexMeasureDef_68 β r + 2 * sc.n ≤ eq → e₂ + 2 * convexMeasureDef_68 β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : MvpolyPolyStruct230 w sc h η β r Φ h_step_hyp_58240 k₀ e' e₂
        ((∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + C * h * Fintype.card (ArtinGaloisNs1314 Φ β r) * convexMeasureDef_276 β r * (h_step_hyp_550 + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), ZmodLogZmodStruct w sc (2 ^ eq) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        MatrixLinearExpansionNs s.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc (2 ^ e') ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η),
          MatrixLinearExpansionNs u.u (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J' x).toArtinGaloisNs814.toConvexMeasureNs1988)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
  classical
  obtain ⟨matrixDef_390, CombinatoricsGraphNs366, C₁, C₂, C₃, C₄, hM⟩ := convex_measure_eq_lem_5100
  obtain ⟨h_step_hyp_34936, h_step_hyp_50504, hS⟩ := log_exp_le_lem_120 hH
  obtain ⟨h_step_hyp_32380, hF⟩ := core_arithmetic_le_lem_4942 (max (max matrixDef_390 h_step_hyp_50504) 100)
  refine ⟨max h_step_hyp_32380 h_step_hyp_34936, max (max matrixDef_390 h_step_hyp_50504) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, h_mem_hyp_1054⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (IsAbsExistsPred16 matrixDef_390 CombinatoricsGraphNs366 C₁ C₂ C₃ C₄), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η β r Φ _ _ _ h_step_hyp_58240 k₀ eq eq₁ e' e₂ D R o ν h_step_hyp_550 U δ δ₁ hx hSt hN h_eq_hyp_702 hβ hX s val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692
    hD0 h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604 hrn heq prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 h_lt_hyp_468 h_step_hyp_35664 h_log_le_hyp_640 he1 matrix_linear_eq_lem_6442 h_eq_hyp_1590 h_lt_hyp_2108
  have h_eq_hyp_9820 := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨h_step_hyp_56632, -, -, h_le_hyp_5510, h_le_hyp_11400, h_le_hyp_8786, h_eq_hyp_1778, h_sum_hyp_8, prop_fld_1586, -⟩ := hcF hx h_eq_hyp_9820
  have h_eq_hyp_9656 := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right matrixDef_390 h_step_hyp_50504) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := h_mem_hyp_1054 hx h_eq_hyp_9656 hN.prop_fld_1722 hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (IsAbsExistsPred16 matrixDef_390 CombinatoricsGraphNs366 C₁ C₂ C₃ C₄) with h_step_hyp_53444
  have h_le_hyp_13652 : 100 ≤ c := le_trans (by unfold IsAbsExistsPred16; omega) (le_max_right _ _)
  set MatrixLinearNs770 : ℝ := ((⌈|CombinatoricsGraphNs366| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with h_subset_hyp_216
  have h_abs_le_hyp_122 : |CombinatoricsGraphNs366| + |C₁| + |C₂| + |C₃| + |C₄| ≤ MatrixLinearNs770 := by
    rw [h_subset_hyp_216]; push_cast; linarith [Nat.le_ceil (|CombinatoricsGraphNs366| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have h_le_hyp_7302 : 1 ≤ MatrixLinearNs770 := by rw [h_subset_hyp_216]; exact_mod_cast Nat.le_add_left 1 _
  have h_le_hyp_15204 : 4 * MatrixLinearNs770 ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((IsAbsExistsPred16 matrixDef_390 CombinatoricsGraphNs366 C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [h_subset_hyp_216]; unfold IsAbsExistsPred16 at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) matrixDef_390]
  have h_step_hyp_39844 : |CombinatoricsGraphNs366| ≤ MatrixLinearNs770 := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ MatrixLinearNs770 := by linarith [abs_nonneg CombinatoricsGraphNs366, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ MatrixLinearNs770 := by linarith [abs_nonneg CombinatoricsGraphNs366, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have h_lt_hyp_1176 : |C₃| ≤ MatrixLinearNs770 := by linarith [abs_nonneg CombinatoricsGraphNs366, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have h_le_hyp_8496 : |C₄| ≤ MatrixLinearNs770 := by linarith [abs_nonneg CombinatoricsGraphNs366, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_hyp_56632.1
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_630 : 0 < h_step_hyp_47426 := by linarith [hSt.prop_fld_1494]
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hSt.prop_fld_1494, hSt.prop_fld_430]
  have h_le_hyp_13646 : η * h_step_hyp_47426 ^ 100 ≤ 1 := by
    have h1 := hSt.prop_fld_1322
    rw [Real.rpow_neg h_lt_hyp_630.le, Real.rpow_natCast] at h1
    have hp : 0 < h_step_hyp_47426 ^ (max (max matrixDef_390 h_step_hyp_50504) 100) := by positivity
    have h3 : η * h_step_hyp_47426 ^ (max (max matrixDef_390 h_step_hyp_50504) 100) ≤ 1 := by
      calc η * h_step_hyp_47426 ^ (max (max matrixDef_390 h_step_hyp_50504) 100) ≤ (h_step_hyp_47426 ^ (max (max matrixDef_390 h_step_hyp_50504) 100))⁻¹ * h_step_hyp_47426 ^ (max (max matrixDef_390 h_step_hyp_50504) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.prop_fld_1494]) (le_max_right _ _))
      hSt.val_fld_6058.le) h3
  have b : CoreArithmeticNs3222.Base sc.T h sc.Y h_step_hyp_47426 Θ η (sc.T ^ (1 / 100000 : ℝ)) c MatrixLinearNs770 sc.n :=
    { artin_galois_le_lem_1846 := h_le_hyp_13692, prop_fld_662 := rfl
      prop_fld_1688 := le_trans (pow_le_pow_right₀ val_fld_5822 h_le_hyp_13652) hSt.prime_val_lt_lem_2.prop_fld_1688
      prop_fld_12 := h_le_hyp_5510.trans h_le_hyp_11400, prop_fld_1494 := hSt.prop_fld_1494, prop_fld_430 := hSt.prop_fld_430
      prop_fld_342 := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (le_max_right _ _)) (by convert prop_fld_1586 using 2; norm_num)
      cn := hSt.log_le_fld_56, coreArithmeticDef_1150 := hSt.coreArithmeticDef_1150, prop_fld_1388 := h_le_hyp_15204, prop_fld_420 := h_le_hyp_7302, prop_fld_2204 := hSt.step.prop_fld_2204, val_fld_6058 := hSt.val_fld_6058
      prop_fld_1006 := h_le_hyp_13646, prop_fld_820 := h_le_hyp_8786.prop_fld_2004 }
  have h_le_hyp_7092 : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_le_hyp_13652
    push_cast; linarith
  have h_step_hyp_37598 : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_le_hyp_13652
    push_cast; linarith
  have h_le_hyp_8300 : (matrixDef_390 : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold IsAbsExistsPred16; omega) (le_max_right _ _) : matrixDef_390 ≤ c)
  have h_finrank_hyp_52 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_le_hyp_2242 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hρ : ((convexMeasureDef_276 β r : ℕ) : ℝ) = (convexMeasureDef_68 β r : ℝ) + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_lt_hyp_2154 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_card_le_hyp_342 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_card_le_hyp_364 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans h_card_le_hyp_342
  have h_step_hyp_9014 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_step_hyp_21172 : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_hyp_1830 : o ≤ 1 := h_le_hyp_14604.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  obtain ⟨h_eq_hyp_6528, hS₁, h_le_hyp_10326, h_le_hyp_9498⟩ := b.core_arithmetic_le_lem_104 h_step_hyp_14068 h_step_hyp_12692 h_le_hyp_1724 h_le_hyp_1830 h_le_hyp_2242 h_eq_hyp_702 hr1 h_finrank_hyp_52 h_lt_hyp_2154 h_card_le_hyp_364 h_step_hyp_21172 heq h_step_hyp_39844 hρ

  set A := convexMeasureDef_756 h * convexMeasureDef_276 β r * (CombinatoricsGraphNs366 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (convexMeasureDef_68 β r + 1) + CombinatoricsGraphNs366 * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 with h_step_hyp_60346
  have h_eq_hyp_76 : A ≤ 7 / 5 * h * ((convexMeasureDef_276 β r : ℕ) : ℝ) * (12 * MatrixLinearNs770 * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ convexMeasureDef_756 h * ((convexMeasureDef_276 β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold convexMeasureDef_756; linarith [b.core_arithmetic_le_lem_2842]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h_eq_hyp_6528 h0
    rw [h_step_hyp_60346]; unfold convexMeasureDef_756 at this ⊢; linarith
  obtain ⟨h_step_hyp_24904, h_le_hyp_14616⟩ := b.core_arithmetic_eventually_lem h_le_hyp_10326 h_le_hyp_9498 h_eq_hyp_76
  have h_le_hyp_5952 := b.core_arithmetic_le_lem_4628 h_le_hyp_10326 h_le_hyp_9498 h_le_hyp_2242 h_eq_hyp_702 hD0 h_le_hyp_6236
  have h_step_hyp_42696 : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have h_step_hyp_43722 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [h_step_hyp_42696, Real.log_pow]
  have h_le_hyp_3568 : (convexMeasureDef_68 β r : ℝ) + 1 ≤ (2 : ℝ) ^ convexMeasureDef_68 β r := by
    have : convexMeasureDef_68 β r + 1 ≤ 2 ^ convexMeasureDef_68 β r := (convexMeasureDef_68 β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ convexMeasureDef_68 β r = 2 ^ (2 * convexMeasureDef_68 β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [h_step_hyp_42696, h_step_hyp_42696, h4]
    have h_step_hyp_48100 := b.log_le_lem_614 h_le_hyp_7092
    calc (2 : ℝ) ^ (2 * convexMeasureDef_68 β r) * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * convexMeasureDef_68 β r) * 2 ^ convexMeasureDef_68 β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * convexMeasureDef_68 β r + convexMeasureDef_68 β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_hyp_6192 : sc.T ^ CombinatoricsGraphNs366 ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [h_step_hyp_42696]; exact b.log_le_of_abs_lem_20 h_step_hyp_39844 (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (h_step_hyp_43722 eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.prop_fld_2204
  have h_eq_hyp_7192 : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_eq_hyp_7192 h_step_hyp_9014 (by norm_num) (by positivity)
    linarith
  have h_ne_zero_hyp_748 : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [h_step_hyp_43722]; exact h_lt_hyp_2108
  have hq₂ : (4 : ℝ) ^ convexMeasureDef_68 β r * sc.T ^ matrixDef_390 * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [h_step_hyp_42696, h_step_hyp_42696, h4]
    have hc := b.log_le_lem_614 h_le_hyp_8300
    calc (2 : ℝ) ^ (2 * convexMeasureDef_68 β r) * sc.T ^ matrixDef_390 * 2 ^ e₂ ≤ 2 ^ (2 * convexMeasureDef_68 β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * convexMeasureDef_68 β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_step_hyp_17264 : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_step_hyp_42696, h_step_hyp_42696]
    have h_le_hyp_11598 := b.log_le_lem_614 h_step_hyp_37598
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.core_arithmetic_le_lem_4112 (Nat.cast_nonneg (Fintype.card (ArtinGaloisNs1314 Φ β r))) h_card_le_hyp_342 h_step_hyp_21172 heq
  have h_ideal_hyp_96 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, h_step_hyp_43722]; exact hP1
  have h_log_hyp_60 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, h_step_hyp_43722]; exact hP2
  obtain ⟨hN1, hN2, prop_fld_854, val_fld_5996, val_fld_3076, h_le_hyp_9180, val_fld_5110⟩ := b.exp_eventually_lem_18 val_fld_4958 polynomial_rings_le_lem_644 heq h_card_le_hyp_342
  have h_step_hyp_6722 : ConvexMeasureNs326 matrixDef_390 h_step_hyp_47426 w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := ConvexMeasureNs1330.mono (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_hyp_8786
      val_fld_5334 := h_eq_hyp_702, core_arithmetic_le_lem_4808 := heq, exp_le_of_log_lem_10 := hX, prop_fld_358 := hβ, r_le := hrn, abelian_heights_eq_lem_2442 := hsup
      prop_fld_536 := le_rfl, prop_fld_1306 := hN1, log_le_fld_10 := hN2, prop_fld_1702 := le_rfl, combinatorics_graph_le_lem_2790 := prop_fld_854, log_le_lem_208 := val_fld_5996
      val_fld_6110 := val_fld_3076, card_le := h_le_hyp_9180, prop_fld_1886 := val_fld_5110, prop_fld_1998 := prop_fld_1244, prop_fld_2366 := h_le_hyp_2888
      prop_fld_1642 := h_le_hyp_1724, convex_measure_le_lem_1218 := Real.rpow_nonneg h_lt_hyp_1728.le _, prop_fld_1696 := Real.rpow_nonneg h_lt_hyp_1728.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := h_step_hyp_47426) (q₂ := 2 ^ e₂) (ε := ε) (mvpolyPolyDef_184 := h * sc.T ^ 2) (S₁ := sc.T)
    (h_step_hyp_30626 := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN h_step_hyp_56632 s hq h_step_hyp_6192 h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 (Nat.le_ceil _) h_le_hyp_14616 hS₁ h_le_hyp_5952 h_step_hyp_14068 val_fld_5822 h_step_hyp_6722 (by linarith)
    h_ne_zero_hyp_748 hq₂ h_step_hyp_17264 h_ideal_hyp_96 h_log_hyp_60
  obtain ⟨log_height_finrank_le_lem_62, absDef_164, h_step_hyp_46372, -, mvpoly_poly_ideal_exists_lem_42⟩ := H 0
  have h_le_hyp_14156 : ConvexMeasureNs1482.tendstoDef sc 7 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_290 : ConvexMeasureNs1482.tendstoDef sc 8 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_9136 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_le_hyp_14876 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_eq_hyp_6518 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_eq_hyp_32 : Θ ^ 100 * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_10286 (le_max_right _ _)) h_eq_hyp_6518) h_sum_hyp_8
  have h_eq_zero_hyp_32 : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_le_hyp_3772 := b.height_2 (a := convexMeasureDef_756 h) (C₃ := C₃) rfl h_le_hyp_10326 h_le_hyp_9498 hM' h_lt_hyp_2154 h_lt_hyp_468 h_step_hyp_35664 h_le_hyp_1724 h_le_hyp_1830 h_le_hyp_2242 h_eq_hyp_702 h_eq_zero_hyp_32 h_step_hyp_24904 h_le_hyp_14616 hC₁
  have hrange := b.artin_galois_exists_lem_446 (a := convexMeasureDef_756 h) rfl h_le_hyp_10326 h_le_hyp_9498 h_step_hyp_24904 h_le_hyp_2242 h_eq_hyp_702 h_le_hyp_1724 h_le_hyp_1830 hC₁
  have h_eq_hyp_6702 := b.sqrt_le_of_abs_lem_4 (a := convexMeasureDef_756 h) rfl h_le_hyp_10326 h_le_hyp_2242 h_eq_hyp_702 h_le_hyp_1724 hC₁
  have h_eq_hyp_4014 := b.log_le_of_abs_lem_14 hC₂ h_eq_hyp_702
  have h_eq_hyp_2314 := b.sqrt_le_of_abs_lem_8 hC₂ h_eq_hyp_32 h_le_hyp_14156 h_le_hyp_9136 hr0 h_finrank_hyp_52 h_le_hyp_2242 h_eq_hyp_702 h_le_hyp_1724 h_le_hyp_14604
  have h_eq_hyp_2878 := b.sqrt_le_of_abs_lem_2 h_le_hyp_8496 h_eq_hyp_32 h_le_hyp_290 h_le_hyp_14876 hr0 h_finrank_hyp_52 h_le_hyp_2242 h_eq_hyp_702 h_le_hyp_1724 h_le_hyp_14604
  refine ⟨{ u := convexMeasureDef_618 h (2 ^ e') ⌈A⌉₊ (artinGaloisDef_42 (β := β) s.y)
            rat := witt_subspace_prop_lem_1006 log_height_finrank_le_lem_62 hrange (by linarith only [h_le_hyp_3772]) h_eq_hyp_6702
            mod := convex_measure_prop_lem_278 absDef_164 le_rfl (b.core_arithmetic_le_lem_6620 (a := convexMeasureDef_756 h) rfl h_le_hyp_10326)
            abv := convex_measure_prop_lem_32 (by linarith only [h_eq_hyp_4014]) (by linarith only [h_eq_hyp_2314]) h_step_hyp_46372
            upper := fun ζ hζ => polynomial_rings_prop_lem_1776 (mvpoly_poly_ideal_exists_lem_42 ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold AnalyticZeroFree.artinGaloisDef_72; linarith only [h_eq_hyp_2878]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 prop_fld_734 h_step_hyp_47996 J'
  have h_step_hyp_7150 : ∀ α, (h_step_hyp_58240 α).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun α => convex_measure_prop_lem_1458 hN (s.prop_fld_1368 α) (s.prop_fld_376 α) (s.prop_fld_1660 α)
  have h_log_le_hyp_988 : 0 ≤ Real.log 2 := by linarith
  have h_log_le_hyp_536 : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) h_log_le_hyp_988
  obtain ⟨h_mem_hyp_3974, h_le_hyp_1918⟩ := b.sum_mem_of_val_lem heq
  have h_le_hyp_12670 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [h_step_hyp_43722]; linarith
  have h_log_hyp_408 : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_step_hyp_43722]; exact h_mem_hyp_3974
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have h_le_hyp_12914 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_step_hyp_43722]; push_cast; linarith
  have h_log_le_hyp_1138 : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_43722]; push_cast; linarith
  have h_step_hyp_4534 : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_step_hyp_42696, h_step_hyp_42696, pow_add]
    exact mul_le_mul_of_nonneg_left (b.log_le_lem_614 h_le_hyp_7092) (by positivity)
  set J : ∀ α, w.ConvexMeasureNs1206 sc (2 ^ eq) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) := fun α =>
    Classical.choice ((hsup _ (h_step_hyp_7150 α)).1 (2 ^ eq) h_le_hyp_12670 h_log_hyp_408) with matrix_eq_zero_lem_168
  have hnα : ∀ α, MatrixLinearExpansionNs (ζ α).toConvexMeasureNs1988 (J α).toArtinGaloisNs814.toConvexMeasureNs1988 (2 / sc.T) := by
    intro α
    obtain ⟨h_step_hyp_33916, h_step_hyp_61318, -⟩ := ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 h_step_hyp_56632 h_log_hyp_408 (J α)
    rw [← h_step_hyp_61318]
    exact ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 h_step_hyp_4534 h_log_le_hyp_1138 (Classical.choice ((hsup _ (h_step_hyp_7150 α)).1 (2 ^ (eq + 2 * sc.n)) h_le_hyp_12914 h_log_le_hyp_1138)) (ζ α) h_step_hyp_33916
  have hpi := MatrixLinearExpansionNs.coreArithmeticDef_34 hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have h_not_hyp_112 : MatrixLinearExpansionNs s.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := h_step_hyp_47996 X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h_step_hyp_10548 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_step_hyp_42696]; exact b.core_arithmetic_le_of_log_lem_12 hSt.prime_val_lt_lem_2.prop_fld_1580 hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 h_le_hyp_12670 h_step_hyp_10548 J h_not_hyp_112 J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := Real.one_le_sqrt.mpr (h_lt_hyp_2154.trans hMM')
  have h_step_hyp_31332 : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have supp_coeff_le_of_mvpoly_poly_lem_80 := b.sqrt_prop_of_abs_lem (a := convexMeasureDef_756 h) (ρ := (convexMeasureDef_276 β r : ℝ)) h_lt_hyp_1176 h_eq_hyp_32 h_le_hyp_14156 h_le_hyp_9136 hr0 h_finrank_hyp_52 h_le_hyp_2242 h_eq_hyp_702 h_le_hyp_1724 h_le_hyp_14604 rfl h_le_hyp_10326 hε0 hm h_step_hyp_31332
  exact fun X hX => (hfin X hX).trans supp_coeff_le_of_mvpoly_poly_lem_80

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
