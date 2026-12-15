module

public import Proofs.CoreArithmetic.CoreArithmeticNs3838LogEqExp
public import Proofs.CoreArithmetic.CoreArithmeticNs3838LogExpLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3838CoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3838CoreArithmeticLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3838CoreArithmeticLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs364InjCardAbs
public import Proofs.CoreArithmetic.CoreArithmeticNs3838CoreArithmetic2254
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3838CoreArithmeticEventually
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

namespace CoreArithmeticNs3838

theorem combinatorics_graph_eq_lem_2488 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, ZmodLogZmodStruct w sc q (F α)) (hζ : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) :
    ∃ ζ' : ∀ α, ZmodLogZmodStruct w sc q (F' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ' α)) ∧
      (fun α => (ζ' α).toConvexMeasureNs1988) = fun α => (ζ α).toConvexMeasureNs1988 := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end CoreArithmeticNs3838


theorem log_le_lem_376 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (CoreArithmeticNs286 : ℕ)
      (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ CoreArithmeticNs286 → (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : CoreArithmeticStruct474 w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), ZmodLogZmodStruct w sc q₁ ((IsLogLePred52 r η ⌊Real.log ε₁ / η⌋ α.2).convex_measure_eq_lem_2594 h η),
      (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) →
      Le IsZmodZmodEqPred20 (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286)
        (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + ConvexMeasureNs1482.tendstoDef sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, h_step_hyp_2664⟩ := CoreArithmeticNs3838.log_card_le_lem_106
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have h_le_hyp_2610 : c₀ ≤ ce := le_of_max_le_left hce
  have h_le_hyp_3372 : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨IsMatrixLinearExistsPred540, IsMatrixLinearEqPred1664, convexMeasureDef_830, h_eq_hyp_3744⟩ := hTS ce h_le_hyp_2610
  obtain ⟨cG, h_eq_hyp_3728⟩ := CoreArithmeticNs3838.log_exp_le_lem_128 c₀ convexMeasureDef_830
  obtain ⟨h_step_hyp_20714, h_exists_hyp_50⟩ := CoreArithmeticNs3838.log_exists_lem_14 IsMatrixLinearEqPred1664 convexMeasureDef_830
  obtain ⟨MatrixLinearNs826, h_step_hyp_27968, cN, hN⟩ := CoreArithmeticNs3838.core_arithmetic_le_lem_3656 IsMatrixLinearEqPred1664 convexMeasureDef_830
  obtain ⟨polynomialRingsDef_178, IsSumEqPred54, hE⟩ := CoreArithmeticNs3838.core_arithmetic_le_lem_6618 IsMatrixLinearExistsPred540 IsMatrixLinearEqPred1664 C₁
  obtain ⟨C, val_fld_5610, h_le_hyp_12124, h_det_le_hyp, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ MatrixLinearNs826 ≤ C ∧ polynomialRingsDef_178 ≤ C :=
    ⟨max (max (max C₁ MatrixLinearNs826) polynomialRingsDef_178) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨artinGaloisDef_324, hI⟩ := h_step_hyp_2664 C h_le_hyp_12124 ce
  obtain ⟨c, polyCoeffSumDef_2, h_le_hyp_8246, h_le_hyp_2026, h_step_hyp_39136, h_mem_hyp_3966⟩ : ∃ c : ℕ, cG ≤ c ∧ h_step_hyp_20714 ≤ c ∧ cN ≤ c ∧ IsSumEqPred54 ≤ c ∧ artinGaloisDef_324 ≤ c :=
    ⟨cG + h_step_hyp_20714 + cN + IsSumEqPred54 + artinGaloisDef_324, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, val_fld_5610, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ CoreArithmeticNs286 D R o ε U δ hS hSt hr1 hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_nonempty_hyp_28 hε0
    prop_fld_734 h_le_hyp_13772 hκ h_step_hyp_62604 h_log_hyp_70 h_step_hyp_29864 h_step_hyp_55648 h_step_hyp_41980 h_le_hyp_8984 h_le_hyp_6664 hD0 hD1 hR1 h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 hU S ζ₁ hζ₁
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_le_hyp_2020 : 0 < h := lt_of_lt_of_le (pow_pos h_lt_hyp_1728 c) hS.prop_fld_1688
  have h_card_hyp_114 : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_lt_hyp_2122 : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨h_step_hyp_56632, matrixLinearDef_1292, h_mem_hyp_2110, h_step_hyp_21130, h_lt_hyp_672, h_step_hyp_6722, h_eq_hyp_6304, h_step_hyp_40434, h_le_hyp_8320⟩ :=
    h_eq_hyp_3728 c polyCoeffSumDef_2 ce h_le_hyp_2610 h_le_hyp_3372 B x Θ sc h η ε₁ _ hS hSt hε0 prop_fld_734 h_le_hyp_13772
  obtain ⟨h_le_hyp_2382, h_le_hyp_4042, h_le_hyp_2212, h_step_hyp_39054, h_le_hyp_11280, h_step_hyp_40896, prop_fld_1586, ⟨R₀, h_le_hyp_7686, h_le_hyp_446⟩, h_mem_hyp_1330, h_step_hyp_14776, h_le_hyp_2576, hΛ, h_card_le_hyp_364⟩ :=
    h_exists_hyp_50 c h_le_hyp_8246 Θ sc h η ε₁ r κ (Fintype.card G) _ hSt h_card_hyp_114 hr1 h_lt_hyp_2122 hε0 prop_fld_734 h_le_hyp_13772 hκ hS.prop_fld_1688
  have h_le_hyp_4088 : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, h_le_hyp_6428, hN2, prop_fld_854, val_fld_5996, val_fld_3076⟩ :=
    hN C h_det_le_hyp c h_le_hyp_2026 sc.T ε₁ κ r q₁ q' h_le_hyp_13692 hε0 prop_fld_734 hr1 h_le_hyp_2576 h_le_hyp_4088 h_step_hyp_29864 h_step_hyp_55648
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have h_step_hyp_25678 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have core_arithmetic_eq_lem_23628 := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul core_arithmetic_eq_lem_23628 h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_hyp_62604
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have h_log_le_hyp_632 : Real.log N ≤ max Θ IsMatrixLinearEqPred1664 := by
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log val_fld_4070 (h_le_hyp_6428.trans h_step_hyp_25678)).trans (h_log_hyp_70.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with artin_galois_exists_lem_838
  set val_fld_1420 : ℕ := ⌈Real.log 2 / η⌉₊ with h_ne_hyp_194
  have h_eq_hyp_7222 : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, log_height_finrank_log_le_lem_8, core_arithmetic_eq_lem_7230⟩ := h_eq_hyp_3744 w sc matrixLinearDef_1292 h_step_hyp_6722 h_eq_hyp_6304 h_step_hyp_40434 h_le_hyp_8320 hS.polynomial_rings_iff_lem_178 h_step_hyp_56632 ε₁ (max Θ IsMatrixLinearEqPred1664) r κ hε0 prop_fld_734
    (by rw [h_mem_hyp_2110]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) h_le_hyp_2382 h_le_hyp_4042 h_le_hyp_2212 (hSt.coreArithmeticDef_1150.trans (le_max_left _ _)) h_le_hyp_11280 h_step_hyp_40896 prop_fld_1586
    (Real.toNNReal (2 / 5 * h)) kl kl val_fld_1420 le_rfl (by rw [h_step_hyp_21130]) (by rw [h_eq_hyp_7222, h_mem_hyp_2110, h_lt_hyp_672]) (by rw [h_mem_hyp_2110])
    (by rw [h_mem_hyp_2110]) N hN2 h_log_le_hyp_632
  obtain ⟨-, -, -, mvpoly_poly_ideal_exists_lem_42⟩ := core_arithmetic_eq_lem_7230 R₀ (by rw [h_eq_hyp_7222]; exact h_le_hyp_7686) (by rw [h_eq_hyp_7222]; exact h_le_hyp_446)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (IsLogLePred52 r η ⌊Real.log ε₁ / η⌋ α.2).convex_measure_eq_lem_2594 h η) =
      fun α => MatrixLinearNs28.IsSumLePred86 matrixLinearDef_1292 kl kl val_fld_1420 (α.1.2, α.2) :=
    funext fun α => CoreArithmeticNs3838.log_eq_of_exp_lem matrixLinearDef_1292 h η ε₁ r κ hr1 h_mem_hyp_2110 hε0 prop_fld_734 h_lt_hyp_672 α.1.2 α.2
  obtain ⟨ζ, h_step_hyp_40526, h_step_hyp_5916⟩ := CoreArithmeticNs3838.combinatorics_graph_eq_lem_2488 hF ζ₁ hζ₁
  have h_step_hyp_57098 : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have h_le_hyp_14168 : (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_log_hyp_122 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_card_le_hyp_364
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_step_hyp_12182 : ∀ v : ConvexMeasureNs188.Node2, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (Filter.mvpolyPolyDef_574 v)
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y)))
      ((CoreArithmeticNs286 : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [h_eq_hyp_7222]
    exact hI c h_mem_hyp_3966 Θ B x w sc h η m r (G × Fin κ) g q q' CoreArithmeticNs286 D R o ε U δ hS hSt hr1 hrm hmn h_step_hyp_33998 h_step_hyp_62604 h_log_hyp_70 h_le_hyp_8984
      h_le_hyp_6664 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 hU S v
  have hle : ∀ v : ConvexMeasureNs188.Node2, Le (MatrixLinearNs28.IsZmodZmodPropPred30 (G := G) 𝓔 N)
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 ((0 : ℕ) : ℝ≥0) id (Filter.convexMeasureDef_10 (w := w) r v (Filter.convexMeasureDef_790 𝓔 N)))
      (ConvexMeasureNs1482.tendstoDef sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (by
      have hl := MatrixLinearNs28.CombinatoricsGraphNs364.combinatorics_graph_prop_of_log_inj_lem h_step_hyp_56632 v 𝓔 N _ Θ hinj log_height_finrank_log_le_lem_8 prop_fld_854 h_step_hyp_25678 h_log_hyp_70 hSt.ge 0
        (by simpa using h_le_hyp_6660) (by simpa using h_mem_hyp_1330) h_card_le_hyp_364 (coreArithmeticDef_846 r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right h_le_hyp_14168 h_step_hyp_57098)
  have hx := mvpoly_poly_ideal_exists_lem_42 G (fun _ => q') (fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (coreArithmeticDef_846 r S.st.y)) (fun _ => 0) (ConvexMeasureNs1482.tendstoDef sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    h_step_hyp_14776 h_log_hyp_122 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left h_le_hyp_6660) (fun _ => prop_fld_854)
    (fun v => CoreArithmeticNs32.convex_measure_prop_of_log_prod_lem_4 (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) CoreArithmeticNs286
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) h_step_hyp_12182 hle q₁ val_fld_5996 val_fld_3076 ζ h_step_hyp_40526
  have h2 := PolynomialRingsNs52.convex_measure_eq_lem_1682 hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + MatrixLinearNs28.matrixLinearDef_392 fun _ : ConvexMeasureNs188.Node2 => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [MatrixLinearNs28.matrixLinearDef_392, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h2 (CoreArithmeticNs3838.core_arithmetic_prop_lem_2254 _ _ _ _ _ ha hb _)
  rw [h_step_hyp_5916] at h3
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have polynomial_rings_lt_lem_106 : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c h_step_hyp_39136 sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 h_le_hyp_1724 (Nat.cast_nonneg _) ha0 polynomial_rings_lt_lem_106

end ArtinDedekindLSeries.CoreArithmeticNs130
