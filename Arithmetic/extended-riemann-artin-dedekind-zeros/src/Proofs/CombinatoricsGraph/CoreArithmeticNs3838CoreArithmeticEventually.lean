module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1078CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs3314PolynomialRingsFinrank
import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

namespace CombinatoricsGraphNs394

theorem core_arithmetic_eventually_lem_2 {mvpolyPolyDef_574 MatrixLinearNs910 polynomial_rings_exists_lem_684 ϖ CoreArithmeticNs286 t : ℝ} (h_step_hyp_22396 : mvpolyPolyDef_574 ≤ 4) (h_step_hyp_58844 : 0 ≤ MatrixLinearNs910) (h_step_hyp_26980 : 0 ≤ polynomial_rings_exists_lem_684) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2) + 4 ≤ CoreArithmeticNs286) : mvpolyPolyDef_574 * MatrixLinearNs910 + t ≤ CoreArithmeticNs286 / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : mvpolyPolyDef_574 * MatrixLinearNs910 ≤ 4 * MatrixLinearNs910 := mul_le_mul_of_nonneg_right h_step_hyp_22396 h_step_hyp_58844
  have h2 : mvpolyPolyDef_574 * MatrixLinearNs910 + t ≤ 4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2 := by linarith
  have h3 : (mvpolyPolyDef_574 * MatrixLinearNs910 + t) * ϖ ≤ (4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem core_arithmetic_le_lem_4212 {mvpolyPolyDef_574 o r T : ℝ} (h_step_hyp_22396 : mvpolyPolyDef_574 ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (h_mem_hyp_1330 : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    mvpolyPolyDef_574 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have val_fld_2864 : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 val_fld_2864
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : mvpolyPolyDef_574 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right h_step_hyp_22396 hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right h_mem_hyp_1330 ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end CombinatoricsGraphNs394

theorem log_card_le_lem_106 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : Node2,
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y)))
        (CoreArithmeticNs286 / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hq hlq h_le_hyp_8984 h_le_hyp_6664
    hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 hδ hU S v
  have h_step_hyp_9860 : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h_step_hyp_41782 : 1000 * (C / 1000) = C := by ring
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [h_step_hyp_55878.ge]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have prop_fld_1586 : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ h_le_hyp_10286 hc).trans h_step_hyp_55878.pow_le
  have h_eq_hyp_1070 : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ val_fld_5822 hc).trans h_step_hyp_62178.prop_fld_1688
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_62178.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ h_le_hyp_4734 hc).trans h_step_hyp_62178.prop_fld_1558
  have h_step_hyp_41162 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_step_hyp_43328 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have val_fld_5668 : 1 ≤ Real.log q := by
    have h_le_hyp_14072 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.artin_galois_le_lem_1846]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_lt_hyp_468 : 0 ≤ coreArithmeticDef_414 S.st.y := by
    unfold coreArithmeticDef_414; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_le_hyp_8874 := CoreArithmeticNs3496.core_arithmetic_le_lem_4434 (by linarith) h_le_hyp_1724 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := CoreArithmeticNs3314.polynomial_rings_prop_of_finrank_lem (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o CoreArithmeticNs286
    (coreArithmeticDef_414 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) h_step_hyp_9860 sc.artin_galois_le_lem_1846 h_step_hyp_55878.ge prop_fld_1586 h_eq_hyp_1070 hΛ h_step_hyp_55878.hT
    (by exact_mod_cast hr1) hrM h_step_hyp_55878.names val_fld_5668 hlq (by rw [h_step_hyp_41782]; exact h_le_hyp_8984) (by rw [h_step_hyp_41782]; exact h_le_hyp_6664)
    hD0 hD1 hR1 h_le_hyp_1724 h_le_hyp_1830 h_lt_hyp_468 h_le_hyp_8874 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨infPlaceFinPlaceDiscrDef, h_le_hyp_1344, h_le_hyp_1528, hTS, h_eq_hyp_7790, hδ1, hδ2, hwit⟩, ⟨h_step_hyp_28538, h_mem_hyp_2902⟩, ⟨h_exp_hyp_100, hσ1, h_step_hyp_59844, h_mem_hyp_1098, heR, h_le_hyp_5946⟩,
      ⟨h_step_hyp_49914, h_step_hyp_16610, h_le_hyp_10610, h_eq_hyp_3258, hc1, -, -⟩, -, -, ⟨-, h_le_hyp_5492, -, -⟩⟩ := N
  have h_card_lt_hyp : ConvexMeasureStruct30 ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_le_hyp_1344, h_le_hyp_1528, hTS, h_eq_hyp_7790, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := CombinatoricsGraphNs1078.log_prop_lem_28 h_card_lt_hyp hr1 (y := S.st.y) (by linarith) hD0 h_le_hyp_1724 h_step_hyp_28538 h_mem_hyp_2902 S.st.rat
  have h_lt_hyp_1960 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_hyp_1098
  have h_step_hyp_1538 := ArtinDedekindLSeries.CoreArithmeticNs32.log_card_le_lem_26 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    h_card_lt_hyp v 0 (by rw [NNReal.coe_zero, add_zero]; exact h_exp_hyp_100) hσ1 h_step_hyp_59844 h_lt_hyp_1960
    (by rw [NNReal.coe_zero, add_zero]; exact heR) h_le_hyp_5946 hrows
  simp only [NNReal.coe_zero, add_zero] at h_step_hyp_1538
  have h_step_hyp_22396 : ((ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [ArtinDedekindLSeries.Filter.mvpolyPolyDef_574] <;> norm_num
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := convex_measure_prop_of_zmod_lem_308 h_card_lt_hyp (ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 v) (by linarith) heR h_le_hyp_5946 h_step_hyp_1538
  have h_le_hyp_3396 : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have h_le_hyp_8238 : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) h_step_hyp_55878.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_8238
      _ ≤ sc.T := h_step_hyp_55878.pow_le
  have h_le_hyp_4630 : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_le_hyp_3396 (by norm_num)
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right prop_fld_1538 val_fld_5668).trans h_le_hyp_5492)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
    rw [← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_mem_hyp_1330 : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine convex_measure_prop_lem_578 (witt_subspace_prop_lem_1006 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_ le_rfl ?_)
  · exact CombinatoricsGraphNs394.core_arithmetic_eventually_lem_2 h_step_hyp_22396 h_step_hyp_16610 h_le_hyp_10610 h_step_hyp_49914 hδ2 hc1
  · exact CombinatoricsGraphNs394.core_arithmetic_le_lem_4212 h_step_hyp_22396 h_le_hyp_1724 (by exact_mod_cast hr1) val_fld_5822 h_mem_hyp_1330

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
