module

public import Proofs.ConvexMeasure.CoreArithmeticNs872AbsExistsPred16
public import Proofs.ConvexMeasure.ConvexMeasureNs526LogExists20
public import Proofs.CoreArithmetic.CoreArithmeticNs872LogCardLePart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs872SqrtLe78
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3386CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs594CoreArithmetic3284
public import Proofs.CoreArithmetic.CoreArithmeticNs1446CombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

set_option maxHeartbeats 800000 in
theorem card_exists_lem_126 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ β h_exists_hyp_18 : ℝ, 0 < β → 0 < h_exists_hyp_18 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ h_step_hyp_42068 : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r)) → CombinatoricsGraphNs h η β r k₀ →
    (convexMeasureDef_68 β r : ℝ) ≤ h_step_hyp_47426 → 1 / β ≤ h_step_hyp_47426 → Real.exp (-(k₀ * η)) ≤ h_step_hyp_47426 →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) h_step_hyp_58240 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), ZmodLogZmodStruct w sc (2 ^ eq) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
    MatrixLinearExpansionNs s.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (h_step_hyp_42068 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ h_step_hyp_47426 →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ h_step_hyp_42068 → h_step_hyp_42068 ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_exists_hyp_18 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (h_exists_hyp_18 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ h_exists_hyp_18 * sc.n →
    3 * sc.n * Real.log sc.Y + (h_exists_hyp_18 + 20) * sc.n + 4 * convexMeasureDef_68 β r ≤ eq * Real.log 2 →
    (h_step_hyp_42068 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (AbelianHeightsNs16 w sc h η (fun p : ArtinGaloisNs1314 Φ β r × Fin ⌈Θ ^ 450⌉₊ => convexMeasureDef_854 (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n))
      (h * (∑ p : ArtinGaloisNs1314 Φ β r × Fin ⌈Θ ^ 450⌉₊, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
          ((eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨h_step_hyp_53090, h_step_hyp_4818, C₁, hC₁, h_eq_hyp_4572⟩ := exp_card_le_lem_10 hH
  obtain ⟨h_step_hyp_60790, h_step_hyp_35060, hsplit⟩ := exp_card_le_lem_4 hH
  obtain ⟨h_step_hyp_46334, h_step_hyp_61084, C₃, h_lt_hyp_1176, h_step_hyp_35236⟩ := log_card_le_lem_10 hH
  obtain ⟨h_step_hyp_42884, h_step_hyp_5822, C₄, -, IsTensorLiouvillePropPred10⟩ := log_card_le_lem_58 hH
  obtain ⟨h_step_hyp_4566, h_step_hyp_19378, hsup⟩ := log_exp_le_lem_120 hH
  refine ⟨h_step_hyp_53090 + h_step_hyp_60790 + h_step_hyp_46334 + h_step_hyp_42884 + h_step_hyp_4566, h_step_hyp_4818 + h_step_hyp_35060 + h_step_hyp_61084 + h_step_hyp_5822 + h_step_hyp_19378, fun ce hce β h_exists_hyp_18 hβ h_lt_hyp_1420 => ?_⟩
  obtain ⟨c₁, h_eq_hyp_4572⟩ := h_eq_hyp_4572 ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, h_step_hyp_35236⟩ := h_step_hyp_35236 ce (by omega)
  obtain ⟨c₄, IsTensorLiouvillePropPred10⟩ := IsTensorLiouvillePropPred10 ce (by omega)
  obtain ⟨h_step_hyp_20200, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have h_le_hyp_10236 : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * h_exists_hyp_18) + C₁ * ((60 / β + 1) + 2) * (h_exists_hyp_18 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (h_exists_hyp_18 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * h_exists_hyp_18) + C₁ * ((60 / β + 1) + 2) * (h_exists_hyp_18 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_step_hyp_20200 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η r Φ _ _ _ h_step_hyp_58240 k₀ eq eq₁ E D R o ν U δ δ₁ h_step_hyp_42068 hx hS hN h_eq_hyp_702 h_step_hyp_40198 hX s ζ hζ h_step_hyp_47996 val_fld_4958 polynomial_rings_le_lem_644
    h_step_hyp_14068 h_step_hyp_12692 h_le_hyp_1724 ho hrn h_step_hyp_12210 prop_fld_1244 hδ h_le_hyp_2888 hδ₁ hε0 prop_fld_734 h_step_hyp_4904 hE hD0 h_le_hyp_6236 hD h_lt_hyp_468 hν h_le_hyp_3394 hdiff hlo h_step_hyp_17672
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_step_hyp_20200 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with h_step_hyp_53444
  set CoreArithmeticNs2082 := (6 * (60 / β + 1) + 11 + 2 * h_exists_hyp_18) + C₁ * ((60 / β + 1) + 2) * (h_exists_hyp_18 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with val_fld_4704
  set N := ⌈Θ ^ 450⌉₊ with h_step_hyp_57466
  set θ := (IsNormLtPred4 β r).toNNReal with h_step_hyp_38700
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hS.prop_fld_430
  have h_lt_hyp_1032 : 0 < η := hS.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 10000 := hS.step.convex_measure_le_lem_2342
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_le_hyp_7616 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_le_hyp_4022 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have val_fld_5668 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hS.prime_val_lt_lem_2.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have h_le_hyp_2696 : 0 ≤ h_exists_hyp_18 * sc.n := mul_nonneg h_lt_hyp_1420.le core_arithmetic_le_lem_1142
  have h_log_le_hyp_398 : 1 ≤ Real.log (h * sc.T) := CoreArithmeticNs1446.combinatorics_graph_le_lem_2672 h_step_hyp_26740 hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have core_arithmetic_mem_lem_832 : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left h_log_le_hyp_398 hc0
      _ ≤ sc.n := hS.log_le_fld_56
  have norm_le_lem_26 : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have h_le_hyp_7990 : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans core_arithmetic_mem_lem_832
  have h_le_hyp_4084 : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans core_arithmetic_mem_lem_832
  have h_card_hyp_30 : Θ ^ c ≤ sc.T := hS.step.pow_le
  have h_le_hyp_4558 : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    CoreArithmeticNs3386.core_arithmetic_le_lem_874 h_le_hyp_10286 h_card_hyp_30 (by norm_num) (by push_cast; linarith)
  have h_le_hyp_6340 : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    CoreArithmeticNs3386.core_arithmetic_le_lem_874 h_le_hyp_10286 h_card_hyp_30 (by norm_num) (by push_cast; linarith)
  have h_le_hyp_14360 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    CoreArithmeticNs3386.core_arithmetic_le_lem_874 h_le_hyp_10286 h_card_hyp_30 (by norm_num) (by push_cast; linarith)
  obtain ⟨h_le_hyp_4490, h_sqrt_le_hyp_16⟩ := CoreArithmeticNs3386.witt_subspace_le_lem_642 (Θ := Θ) (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ h_le_hyp_10286 hab
  have h_le_hyp_2356 : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_6660
  have matrix_linear_exists_lem_1318 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_38256 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ Θ := hS.step.names
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_le_hyp_1950 : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h_le_hyp_7788 := Real.sqrt_nonneg η
  obtain ⟨hsq, h_le_hyp_522⟩ := CoreArithmeticNs1446.convex_measure_le_lem_3940 h_lt_hyp_1032 h_le_hyp_6070
  have h_ne_zero_hyp_1834 : 0 ≤ δ + Real.sqrt η := by linarith
  have h_sqrt_le_hyp_28 : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have h_le_hyp_10372 : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have h_le_hyp_11332 : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have h_lt_hyp_388 : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr val_fld_2864.le
  have polynomial_rings_eq_lem_496 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have h_ne_zero_hyp_982 : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have IsCoreArithmeticEqPred2394 : MatrixLinearNs1402 ce c₁ h_step_hyp_4818 B x h_step_hyp_47426 Θ sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    MatrixLinearNs1402.mono hx (by omega) (by omega) le_rfl hS
  have h_step_hyp_26308 : MatrixLinearNs1402 ce h_step_hyp_20200 h_step_hyp_19378 B x h_step_hyp_47426 Θ sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    MatrixLinearNs1402.mono hx (by omega) (by omega) le_rfl hS
  have h_card_le_hyp_286 : ((2 * Fintype.card (ArtinGaloisNs1314 Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [deriv_coeff_nat_deg_le_lem_6 2 6 (by norm_num)]
  have h_card_le_hyp_350 : ((2 * Fintype.card (ArtinGaloisNs1314 Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [deriv_coeff_nat_deg_le_lem_6 2 18 (by norm_num)]
  have h_le_hyp_8788 : ((Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul h_step_hyp_38256 h_le_hyp_4490 val_fld_4070 h_le_hyp_6660
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := deriv_coeff_nat_deg_le_lem_6 _ _ (by norm_num)
  have h_step_hyp_2316 : MatrixLinearNs1402 ce c₂ h_step_hyp_35060 B x h_step_hyp_47426 (Θ ^ 6) sc h η (2 * Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    MatrixLinearNs1402.pow hx (by norm_num) h_card_le_hyp_286 (MatrixLinearNs1402.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_step_hyp_15700 : MatrixLinearNs1402 ce c₃ h_step_hyp_61084 B x h_step_hyp_47426 (Θ ^ 18) sc h η (2 * Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    MatrixLinearNs1402.pow hx (by norm_num) h_card_le_hyp_350 (MatrixLinearNs1402.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_step_hyp_44950 : MatrixLinearNs1402 ce c₄ h_step_hyp_5822 B x h_step_hyp_47426 (Θ ^ 700) sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N)) :=
    MatrixLinearNs1402.pow hx (by norm_num) h_le_hyp_8788 (MatrixLinearNs1402.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨h_eq_hyp_5116, h_eq_hyp_8710, h_step_hyp_40784, h_step_hyp_39754, h_step_hyp_8972, h_step_hyp_14224, hUt⟩ := CoreArithmeticNs1446.polynomial_rings_le_of_abs_lem_16 hΘ h_le_hyp_4558 val_fld_4958 polynomial_rings_le_lem_644
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx h_step_hyp_26308 hN.prop_fld_1722 hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.prop_fld_1722
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, h_lt_hyp_1032.le⟩))
  have h_step_hyp_11456 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_step_hyp_36886 : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 h_step_hyp_11456
    linarith
  have h_le_hyp_640 : (eq₁ : ℝ) ≤ eq := by exact_mod_cast h_le_hyp_3394
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) val_fld_5668
  have h_ne_zero_hyp_1030 : 20 * (sc.n : ℝ) ≤ h_step_hyp_47426 := by linarith
  have h_step_hyp_12594 : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have h_le_hyp_6400 : h_exists_hyp_18 * sc.n ≤ h_step_hyp_47426 := by linarith
  have log_height_abs_le_lem : 4 * convexMeasureDef_68 β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * convexMeasureDef_68 β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have h_eq_hyp_7072 : ((eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n + 3 * convexMeasureDef_68 β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_eq_hyp_3654 : ((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * convexMeasureDef_68 β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * convexMeasureDef_68 β r - 2 * sc.n + 3 * convexMeasureDef_68 β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have h_eq_hyp_6768 : ((eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n + 3 * convexMeasureDef_68 β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_log_le_hyp_216 : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [h_eq_hyp_7072]; exact CoreArithmeticNs1446.abelian_heights_eq_lem_6 h_le_hyp_4022 val_fld_5668 h_le_hyp_2696 core_arithmetic_le_lem_1142 ha0 hdiff hlo
  have h_log_hyp_56 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans h_log_le_hyp_216
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) h_le_hyp_4022.le
  have h_log_hyp_420 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * convexMeasureDef_68 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := h_log_hyp_56.trans (hmono _ _ (by omega))
  have h_log_le_hyp_670 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * convexMeasureDef_68 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_log_le_hyp_216.trans (hmono _ _ (by omega))
  have h_log_le_hyp_40 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_log_le_hyp_670.trans (hmono _ _ (by omega))
  have h_le_hyp_8944 : ((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ h_step_hyp_47426 := (hmono _ _ (by omega)).trans h_step_hyp_12210
  have h_log_le_hyp_666 : ((eq - 3 * convexMeasureDef_68 β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ h_step_hyp_47426 := (hmono _ _ (by omega)).trans h_step_hyp_12210
  have h_lt_hyp_398 : C₁ * h_step_hyp_42068 ≤ 1 / 400 := CoreArithmeticNs1446.core_arithmetic_le_lem_4354 hε0 h_le_hyp_7788 hn1 h_step_hyp_12594 h_le_hyp_7990 h_step_hyp_17672
  have h_sqrt_le_hyp_62 : 0 ≤ C₁ * h_step_hyp_42068 + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) h_le_hyp_7788
  have hε₁ : C₁ * h_step_hyp_42068 + Real.sqrt η ≤ 1 := by linarith
  have h_sqrt_le_hyp_92 : 0 ≤ C₁ * h_step_hyp_42068 + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * h_step_hyp_42068 + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have h_step_hyp_22006 : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  obtain ⟨ho₁, ho₂, h_step_hyp_29078, h_supp_eq_hyp_26⟩ := CoreArithmeticNs1446.core_arithmetic_le_lem_2452 hΘ val_fld_5822 h_le_hyp_14360 h_le_hyp_1724 ho (Real.sqrt_nonneg _) h_sqrt_le_hyp_16
  obtain ⟨h_le_hyp_13672, h_supp_mem_hyp_58, hΛ, he₀⟩ := CoreArithmeticNs1446.card_eq_lem_300 hΘ val_fld_5822 h_le_hyp_6340 val_fld_4070 h_le_hyp_4490 (Real.sqrt_nonneg _) h_sqrt_le_hyp_16
  have h_le_hyp_6040 : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (h_exists_hyp_18 * r) := by
    have h0 : 0 ≤ h_exists_hyp_18 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg h_lt_hyp_1420.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ h_lt_hyp_468 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have h_eq_hyp_6270 : h_exists_hyp_18 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_7616 h_lt_hyp_1420.le
    linarith
  obtain ⟨u, h_nat_deg_hyp_74⟩ := h_eq_hyp_4572 (e' := eq - 3 * convexMeasureDef_68 β r - 2 * sc.n) (e₂ := eq₁ - 3 * convexMeasureDef_68 β r - 4 * sc.n) (h_step_hyp_550 := h_exists_hyp_18 * r)
    hx IsCoreArithmeticEqPred2394 hN h_eq_hyp_702 h_step_hyp_40198 hX s h_eq_hyp_5116 h_eq_hyp_8710 h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236 h_le_hyp_1724 ho' hrn h_step_hyp_12210 prop_fld_1244 (by linarith) h_le_hyp_2888 (by linarith) h_lt_hyp_468
    h_le_hyp_6040 h_eq_hyp_6270 (by omega) (by omega) (by omega) h_log_hyp_420
  have matrix_eq_zero_lem_168 := h_nat_deg_hyp_74 h_log_le_hyp_40 ζ hζ h_step_hyp_42068 hε0 prop_fld_734 h_step_hyp_47996
  have h_le_hyp_860 : TensorLiouvilleNs168.logDef_38 η ≤ logDef_50 η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) h_lt_hyp_1032.le)
  have h_step_hyp_2238 : ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) → P.ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.prop_fld_1722 (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 h_le_hyp_860⟩⟩
  have h_step_hyp_39508 : ∀ x : ArtinGaloisNs1314 Φ β r, (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) := core_arithmetic_prop_lem_3568 hN (core_arithmetic_prop_lem_2476 hN s)
  have h_step_hyp_14630 : ∀ x : ArtinGaloisNs1314 Φ β r, (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    core_arithmetic_prop_lem_1776 hN
  have h_eq_hyp_7420 : ∀ x : ArtinGaloisNs1314 Φ β r, (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun x => h_step_hyp_2238 _ (h_step_hyp_39508 x)
  have h_step_hyp_13560 : ∀ x : ArtinGaloisNs1314 Φ β r, (convexMeasureDef_86 (Φ := Φ) (β := β) (r := r) h η k₀ x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun x =>
    ArtinDedekindLSeries.CutOutInWeight.convex_measure_prop_lem_808 hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have h_step_hyp_58920 : ∀ x : ArtinGaloisNs1314 Φ β r, (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun x =>
    ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.combinatorics_graph_prop_lem_146 hN.h_pos hN.val_fld_6058 hN.val_fld_5168 hN.prop_fld_1198 hN.prop_fld_2116 hN.prop_fld_1722 x
  have h_ne_zero_hyp_2022 : 0 ≤ IsNormLtPred4 β r := by linarith [(core_arithmetic_le_lem_1960 hN).1]
  have h_step_hyp_12154 : (θ : ℝ) = IsNormLtPred4 β r := by rw [h_step_hyp_38700]; exact Real.coe_toNNReal _ h_ne_zero_hyp_2022
  have h_le_hyp_7072 : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [h_step_hyp_12154]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(core_arithmetic_le_lem_1960 hN).1]
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by rw [h_step_hyp_12154]; exact (core_arithmetic_le_lem_1960 hN).2
  have hS0 : 0 ≤ ∑ l, (convexMeasureDef_380 β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have h_le_hyp_3952 : ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ convexMeasureDef_68 β r + 1 := sum_le_lem_1260 hN
  have h_le_hyp_12304 : C₁ ≤ Θ := by linarith
  have h_step_hyp_48934 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by simp [convexMeasureDef_276]
  obtain ⟨h_le_hyp_13018, h_step_hyp_20676⟩ := CoreArithmeticNs1446.cont_le_lem_22 (S := ∑ l, (convexMeasureDef_380 β r l : ℝ)) (W := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ))
    (ρ := (convexMeasureDef_276 β r : ℝ)) (X := h_exists_hyp_18 * r + 1) hΘ hS0 (by linarith) hD0 h_le_hyp_6236 (by linarith) h_le_hyp_12304 infPlaceFinPlaceDiscrDef
    (Nat.cast_nonneg _) h_step_hyp_38256 (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg h_lt_hyp_1420.le hr0) zero_le_one) (by linarith)
  have h_le_hyp_11480 : (∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + C₁ * h * Fintype.card (ArtinGaloisNs1314 Φ β r) * convexMeasureDef_276 β r * (h_exists_hyp_18 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨matrix_linear_le_lem_1054⟩ := hsplit (K := convexMeasureDef_426 (β := β) h η h_step_hyp_58240) (P' := convexMeasureDef_86 (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * convexMeasureDef_68 β r - 2 * sc.n)
    (ex := eq - 3 * convexMeasureDef_68 β r - 4 * sc.n) (e₂ := eq₁ - 3 * convexMeasureDef_68 β r - 4 * sc.n) (e₃ := eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n)
    (ε := C₁ * h_step_hyp_42068 + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx h_step_hyp_2316 hN.prop_fld_1722 hX hrn h_eq_hyp_7420 h_step_hyp_13560 h_step_hyp_58920 h_le_hyp_7072
    h_le_hyp_10488 (core_arithmetic_prop_lem_3346 hN s) (core_arithmetic_prop_lem_914 hN) h_step_hyp_40784 h_step_hyp_39754 (by positivity) le_rfl h_le_hyp_13018 h_le_hyp_11480
    (add_nonneg (mul_nonneg h_le_hyp_6660 h_le_hyp_1724) polynomial_rings_eq_lem_496) ho₁ h_le_hyp_8944 h_ne_zero_hyp_1834 (by linarith) h_sqrt_le_hyp_28 (by linarith) h_sqrt_le_hyp_62 hε₁ h_log_le_hyp_40
    (by omega) (by omega) (by omega) (by omega) h_log_hyp_56 matrix_eq_zero_lem_168 u.rat u.abv u.upper u.mod
  have h_le_hyp_14358 : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have h_le_hyp_440 : (∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + C₁ * h * Fintype.card (ArtinGaloisNs1314 Φ β r) * convexMeasureDef_276 β r * (h_exists_hyp_18 * r + 1) + h ≤
      h * Θ ^ 18 := h_step_hyp_20676.trans (mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 6 18 (by norm_num)) infPlaceFinPlaceDiscrDef)
  have h_le_hyp_8418 : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have h_step_hyp_13280 : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ h_le_hyp_10286 (show 18 ≠ 0 by norm_num)]
  have h_step_hyp_53286 : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  obtain ⟨v, h_step_hyp_44396, h_step_hyp_61548, h_step_hyp_27328, h_step_hyp_34524⟩ := h_step_hyp_35236 N hx h_step_hyp_15700 h_step_hyp_8972 h_step_hyp_14224 (by positivity) h_le_hyp_14358 (by linarith) h_le_hyp_440
    (add_nonneg (add_nonneg (mul_nonneg h_le_hyp_6660 h_le_hyp_1724) polynomial_rings_eq_lem_496) polynomial_rings_eq_lem_496) ho₂ hrn h_le_hyp_8944 h_le_hyp_10372 hδ₂ h_le_hyp_11332 h_step_hyp_22006 h_sqrt_le_hyp_92 hε₂ h_step_hyp_39508 h_step_hyp_14630 (by norm_num) h_step_hyp_13280 h_lt_hyp_388 h_step_hyp_53286
    (by omega) h_log_le_hyp_670 h_le_hyp_8418 h_le_hyp_13672 matrix_linear_le_lem_1054
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + C₁ * h * Fintype.card (ArtinGaloisNs1314 Φ β r) * convexMeasureDef_276 β r *
      (h_exists_hyp_18 * r + 1) + h - h * (∑ α, AbelianHeightsNs136.wt (convexMeasureDef_368 θ (convexMeasureDef_426 (β := β) h η h_step_hyp_58240) α) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
      ((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (ArtinGaloisNs1314 Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * h_step_hyp_42068 + Real.sqrt η + η) * sc.n *
        (((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with h_step_hyp_51646
  have hv' : WittSubspaceNs42 v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    witt_subspace_prop_lem_1006 h_step_hyp_44396 le_rfl (le_max_left _ _) le_rfl
  have h_le_hyp_2850 : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq h_le_hyp_6070 (by norm_num)
  have h_le_hyp_2730 : 0 ≤ ∑ x, AbelianHeightsNs136.wt (convexMeasureDef_368 θ (convexMeasureDef_426 (β := β) h η h_step_hyp_58240) x) η r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    Finset.sum_nonneg fun x _ => (convex_measure_le_lem_2490 h_lt_hyp_1032 h_le_hyp_2850 ((core_arithmetic_prop_lem_2094 θ h_step_hyp_39508 x).2.1)).1
  have h_le_hyp_9130 : 0 ≤ ∑ x, AbelianHeightsNs136.wt (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    Finset.sum_nonneg fun x _ => (convex_measure_le_lem_2490 h_lt_hyp_1032 h_le_hyp_2850 ((h_step_hyp_14630 x).2.1)).1
  have h_le_hyp_13610 : 0 ≤ ((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022.le
  have h_le_hyp_2572 : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg infPlaceFinPlaceDiscrDef (by positivity))
    exact CoreArithmeticNs1446.core_arithmetic_le_lem_3264 hΘ val_fld_4070 h_le_hyp_4490 h_step_hyp_20676
      (mul_nonneg (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef h_le_hyp_2730) (Nat.cast_nonneg _)) h_le_hyp_4022.le) (by linarith) (by linarith) infPlaceFinPlaceDiscrDef
      (Nat.cast_nonneg _) h_step_hyp_38256 core_arithmetic_le_lem_1142 (by linarith) h_sqrt_le_hyp_92 (by linarith) h_le_hyp_13610 (by linarith)
  have h_step_hyp_50442 : ∀ p : ArtinGaloisNs1314 Φ β r × Fin N, (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η p.1).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    fun p => core_arithmetic_prop_lem_1776 hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, h_le_hyp_1950⟩⟩
  obtain ⟨st⟩ := IsTensorLiouvillePropPred10 (P := fun p : ArtinGaloisNs1314 Φ β r × Fin N => convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * convexMeasureDef_68 β r - 8 * sc.n) (e'' := eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n) v hx h_step_hyp_44950 h_step_hyp_8972 h_step_hyp_14224 (by positivity) h_supp_mem_hyp_58
    (le_max_right _ _) h_le_hyp_2572 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg h_le_hyp_6660 h_le_hyp_1724) polynomial_rings_eq_lem_496) polynomial_rings_eq_lem_496)) polynomial_rings_eq_lem_496) h_step_hyp_29078 hrn h_log_le_hyp_666 h_le_hyp_10372 hδ₂ h_le_hyp_11332 h_step_hyp_22006 h_step_hyp_50442
    hv' h_step_hyp_27328 h_step_hyp_34524 (by positivity) hΛ (mul_nonneg (by positivity) h_lt_hyp_388) he₀ h_step_hyp_61548 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_card_hyp_8 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have h_sum_hyp_122 : ∑ x, AbelianHeightsNs136.wt (convexMeasureDef_368 θ (convexMeasureDef_426 (β := β) h η h_step_hyp_58240) x) η r 0 (TensorLiouvilleNs168.logDef_38 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) * r := by
    rw [← h_card_hyp_8]
    calc _ ≤ ∑ _x : ArtinGaloisNs1314 Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (convex_measure_le_lem_2490 h_lt_hyp_1032 h_le_hyp_2850 ((core_arithmetic_prop_lem_2094 θ h_step_hyp_39508 x).2.1)).2
      _ = _ := by simp
  have h_sum_hyp_232 : ∑ x, AbelianHeightsNs136.wt (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (TensorLiouvilleNs168.logDef_38 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) * r := by
    rw [← h_card_hyp_8]
    calc _ ≤ ∑ _x : ArtinGaloisNs1314 Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (convex_measure_le_lem_2490 h_lt_hyp_1032 h_le_hyp_2850 ((h_step_hyp_14630 x).2.1)).2
      _ = _ := by simp
  have h_mem_hyp_1024 : (∑ l, (convexMeasureDef_380 β r l : ℝ)) * (∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : ArtinGaloisNs1314 Φ β r, AbelianHeightsNs136.wt (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x) η r 0 (TensorLiouvilleNs168.logDef_38 η) := by
    rw [core_arithmetic_prop_of_sum_lem_12 hN h_step_hyp_58240]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (log_eq_lem_92 hN s α).symm
  have h_le_hyp_10222 : (convexMeasureDef_68 β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (convexMeasureDef_68 β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have h_sqrt_hyp_8 : (C₁ * h_step_hyp_42068 + Real.sqrt η + η) * sc.n * (((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have sumDef_200 : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_7788
    have core_arithmetic_le_lem_1694 : C₁ * h_step_hyp_42068 + Real.sqrt η + η ≤ (C₁ + 2) * (h_step_hyp_42068 + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ h_le_hyp_13610 ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (h_step_hyp_42068 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right core_arithmetic_le_lem_1694 core_arithmetic_le_lem_1142) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) core_arithmetic_le_lem_1142)
      _ = (C₁ + 2) * ((h_step_hyp_42068 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_step_hyp_17672 (by linarith)
  have h_step_hyp_12836 := CoreArithmeticNs594.core_arithmetic_prop_lem_3284 (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (convexMeasureDef_68 β r : ℝ)) (ρ := (convexMeasureDef_276 β r : ℝ)) (h_exists_hyp_18 := h_exists_hyp_18) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * h_step_hyp_42068 + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * convexMeasureDef_68 β r - 2 * sc.n : ℕ) : ℝ))
    infPlaceFinPlaceDiscrDef (by exact_mod_cast h_le_hyp_1950) hM1 hn1 hr0 h_le_hyp_7616 ha0 hA h_le_hyp_10222 h_step_hyp_48934 h_lt_hyp_1420.le (by linarith) (by linarith) h_step_hyp_4904 h_le_hyp_4022.le
    val_fld_5668 hD hS0 h_le_hyp_3952 h_mem_hyp_1024 (core_arithmetic_prop_of_sum_lem_86 hN s) h_le_hyp_2730 h_sum_hyp_122 h_le_hyp_9130 h_sum_hyp_232 (by rw [h_eq_hyp_3654]; linarith)
    (by rw [h_eq_hyp_3654]; linarith) (by rw [h_eq_hyp_6768]; linarith) (by rw [h_eq_hyp_6768]; linarith) (by linarith) h_sqrt_hyp_8
  have h_le_hyp_7568 : D₃ + h ≤ h * ((N : ℝ) * ∑ x, AbelianHeightsNs136.wt (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
      (((eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      CoreArithmeticNs2082 * h * (Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [h_step_hyp_51646, h_card_hyp_8]; exact h_step_hyp_12836
  have h_eq_hyp_4528 : ∑ p : ArtinGaloisNs1314 Φ β r × Fin N, AbelianHeightsNs136.wt (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η) =
      (N : ℝ) * ∑ x, AbelianHeightsNs136.wt (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (TensorLiouvilleNs168.logDef_38 η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have h_card_eq_hyp_64 : ((Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((convexMeasureDef_68 β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (ArtinGaloisNs1314 Φ β r), Fintype.card_fin]; push_cast; rw [h_card_hyp_8]
  refine (AbelianHeightsNs16.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [h_eq_hyp_4528, h_card_eq_hyp_64]
    refine CoreArithmeticNs1446.core_arithmetic_le_lem_1282 infPlaceFinPlaceDiscrDef ?_ ?_ h_step_hyp_4904 hn1 h_le_hyp_10236 h_le_hyp_7568
    · exact mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef (mul_nonneg val_fld_4070 h_le_hyp_9130)) (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast h_le_hyp_1950)
  · rw [← pow_mul]
  · exact h_supp_eq_hyp_26
  · exact CoreArithmeticNs1446.integral_le_lem core_arithmetic_le_lem_1142 prop_fld_1244 h_le_hyp_2888 h_le_hyp_7788 h_le_hyp_522 (by linarith)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
