module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1188CombinatoricsGraph1564
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3838CoreArithmeticEventually
public import Proofs.CoreArithmetic.CoreArithmeticNs318LogExists62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs504CombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3816

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096

open Classical

set_option maxHeartbeats 800000 in
theorem card_le_lem_1080 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodLogZmodStruct w sc q' ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_21908, hI⟩ := CoreArithmeticNs1188.card_le_lem_108 hH hT
  obtain ⟨h_step_hyp_19470, hF⟩ := CombinatoricsGraphNs678.CoreArithmeticNs318.log_exists_lem_62 hH
  obtain ⟨C₄, h_le_hyp_8496, hK⟩ := CoreArithmeticNs3838.log_card_le_lem_106
  refine ⟨max (max h_step_hyp_21908 h_step_hyp_19470) 20, fun ce hce => ?_⟩
  have h_le_hyp_3372 : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨artinGaloisDef_324, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨IsTensorLiouvilleLePred, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max artinGaloisDef_324 cF) (max IsTensorLiouvilleLePred (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have h_mem_hyp_3966 : artinGaloisDef_324 ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have h_le_hyp_15204 : IsTensorLiouvilleLePred ≤ c := by omega
  have h_eq_hyp_5226 : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ hS hSt hr1 hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_step_hyp_62604 hlq hq'
    h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 S
  have h_compact_hyp_6 : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have h_step_hyp_34548 : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have prop_fld_1586 : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul h_le_hyp_6660.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  generalize h_step_hyp_31958 : sc.T ^ (1 / 2000 : ℝ) = CoreArithmeticNs2740 at hS2 hL
  have h_le_hyp_2042 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 3
  have h_le_hyp_1456 : (10 : ℝ) ^ 6 ≤ CoreArithmeticNs2740 := h_le_hyp_2042.trans hS2
  have h_le_hyp_13296 : Θ ≤ CoreArithmeticNs2740 := (le_self_pow₀ h_le_hyp_10286 (by norm_num)).trans hS2
  have h_le_hyp_9612 : (10 : ℝ) ^ 6 * CoreArithmeticNs2740 ≤ CoreArithmeticNs2740 ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h_le_hyp_1456 (by linarith)
  have h_le_hyp_4864 : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have h_ne_zero_hyp_832 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_eq_hyp_3026 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.coreArithmeticDef_1150]
    · rw [hS.polynomial_rings_iff_lem_178, Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)

  have h_le_hyp_2728 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (by positivity) (h_le_hyp_2728.trans hS.prop_fld_1688)
  have val_fld_6406 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_13692 val_fld_2864.le
  have h_eq_hyp_1070 : 100 * sc.T ≤ h := by linarith [hS.prop_fld_1688]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_lt_hyp_78 : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) val_fld_5822
  have h_le_hyp_3136 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_le_hyp_4734) hS.convex_measure_le_lem_1784
  have h_le_hyp_11368 : 1 ≤ sc.Y := h_le_hyp_3136.trans sc.combinatorics_graph_le_lem_1604
  have h_le_hyp_10924 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_11368 (by omega)) (by positivity)) hq'
  have h_le_hyp_7746 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_mem_hyp_2086 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_hyp_25678 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ val_fld_5822)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_hyp_62604
  have h_log_le_hyp_1144 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) h_step_hyp_25678
  have h_log_le_hyp_344 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans h_eq_hyp_3026
  have h_log_le_hyp_680 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_1144.trans h_log_le_hyp_344
  have h_log_le_hyp_1080 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_114 : Real.log q ≤ sc.T := h_log_le_hyp_344.trans h_ne_zero_hyp_832
  have h_log_le_hyp_568 : Real.log q' ≤ sc.T := h_log_le_hyp_680.trans h_ne_zero_hyp_832
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have h_ne_zero_hyp_528 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr val_fld_2864
  haveI : NeZero Q := ⟨by rw [h_step_hyp_55996]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ h_ne_zero_hyp_528.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast h_ne_zero_hyp_528
  have h_eq_hyp_4110 : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [h_step_hyp_55996]; push_cast; ring
  have h_le_hyp_468 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_hyp_6568 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one val_fld_2864.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [h_eq_hyp_4110]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le h_le_hyp_468 10) (by linarith)
  have h_le_hyp_12938 : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822)
    linarith
  have h_le_hyp_5538 : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have h_log_hyp_482 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * CoreArithmeticNs2740 := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = CoreArithmeticNs2740 := by
      rw [← h_step_hyp_31958, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_eq_hyp_4110, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [h_le_hyp_9612, hlq, h_le_hyp_13296, h_log_hyp_482, h_le_hyp_1456]
  have h_log_le_hyp_626 : Real.log Q ≤ sc.T := h_log_hyp_64.trans h_ne_zero_hyp_832
  have val_fld_2938 : 100 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  have h_step_hyp_47188 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le val_fld_5822
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_le_hyp_4734 (by omega)
    linarith [hS.prop_fld_2206]
  obtain ⟨R₀, h_step_hyp_13840⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_7686 : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [h_step_hyp_13840]; exact Nat.le_ceil _
  have h_le_hyp_446 : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [h_step_hyp_13840]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_47188 (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have h_card_hyp_100 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr coeff_ne_zero_of_val_lem
  have h_eq_hyp_1778 : CoreArithmeticNs286 ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := prop_fld_1586 C h_compact_hyp_6
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.polynomial_rings_le_lem_1844]
    have h2 : (CoreArithmeticNs286 : ℝ) ≤ R₀ := by
      calc (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C := h_le_hyp_6664
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := h_le_hyp_7686
    have h3 : CoreArithmeticNs286 ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ h_card_hyp_100)
  have h_step_hyp_24374 : ∀ a, (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := fun a =>
    CombinatoricsGraphNs504.log_prop_of_exp_lem h_lt_hyp_1032 (fun k => h_step_hyp_33998.1 a k) (fun k => h_step_hyp_33998.2 a k)
  have h_eq_hyp_9056 : ∀ α : σ₀ × Fin (r + 1), (IsCoreArithmeticLtPred40 r (g α.1) α.2).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := fun α =>
    CombinatoricsGraphNs504.log_prop_lem_26 h_lt_hyp_1032 hr1 (fun k => h_step_hyp_33998.1 α.1 k) (fun k => h_step_hyp_33998.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn h_le_hyp_10924
  have J : ∀ a, w.ConvexMeasureNs1206 sc q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η) := fun a =>
    Classical.choice ((hFc _ (h_step_hyp_24374 a)).2 q h_step_hyp_25678 h_log_le_hyp_114)
  have h_le_hyp_11868 : ∀ a, w.ConvexMeasureNs1206 sc Q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η) := fun a =>
    Classical.choice ((hFc _ (h_step_hyp_24374 a)).2 Q h_le_hyp_12938 h_log_le_hyp_626)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.ConvexMeasureNs1206 sc q' ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η) := fun α =>
    Classical.choice ((hFc _ (h_eq_hyp_9056 α)).2 q' le_rfl h_log_le_hyp_568)
  have coreArithmeticDef_2274 := CombinatoricsGraphNs504.combinatorics_graph_eq_of_log_lem S.st h_step_hyp_56632 h_log_le_hyp_344 hQ h_log_hyp_64 h_le_hyp_11868 J
  obtain ⟨combinatoricsGraphDef_556, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at coreArithmeticDef_2274
  have h_le_hyp_7362 : 0 ≤ combinatoricsGraphDef_556 := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) val_fld_2864.le) (Real.sqrt_nonneg _))
  have hrows := CombinatoricsGraphNs504.sqrt_prop_lem r h_le_hyp_7362 coreArithmeticDef_2274
  have h_step_hyp_22396 : ∀ v : Option ℤ, ((ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [ArtinDedekindLSeries.Filter.mvpolyPolyDef_574] <;> norm_num
  have h_coeff_nat_deg_mem_hyp : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * combinatoricsGraphDef_556 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) h_le_hyp_7362
  have val_fld_5684 : ∀ i : Fin 3, MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 (ArtinDedekindLSeries.Filter.injAbsDef_2 i))
        (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinDedekindLSeries.Filter.injAbsDef_2 i) 0 (coreArithmeticDef_846 r S.st.y)))
      (ConvexMeasureNs1988.smul (ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 (ArtinDedekindLSeries.Filter.injAbsDef_2 i))
        (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinDedekindLSeries.Filter.injAbsDef_2 i) 0
          (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988))))
      (4 * (r * Real.sqrt (r + 1) * combinatoricsGraphDef_556)) := fun i =>
    artin_galois_subset_lem_36 (MatrixLinearExpansionNs.smul _ (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (h_step_hyp_22396 _) h_coeff_nat_deg_mem_hyp)
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have h_step_hyp_53834 : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg val_fld_2864.le (1 / 1000 : ℝ)
    linarith
  have h_step_hyp_2664 := fun v => hK c h_le_hyp_15204 Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ hS hSt hr1 hrm hmn h_step_hyp_33998 h_step_hyp_62604 hlq
    h_le_hyp_8984 h_le_hyp_6664 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 hδ h_step_hyp_53834 S v
  have h1 : MatrixLinearExpansionNs (ArtinDedekindLSeries.Filter.convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286 fun v =>
        CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
      (ArtinDedekindLSeries.Filter.convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := MatrixLinearExpansionNs.smul 3 (convex_measure_prop_of_inj_lem_2 ArtinDedekindLSeries.Filter.inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) h_lt_hyp_78 h_eq_hyp_1778
      (fun i => ConvexMeasureNs1988.smul (ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 (ArtinDedekindLSeries.Filter.injAbsDef_2 i))
        (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinDedekindLSeries.Filter.injAbsDef_2 i) 0 (coreArithmeticDef_846 r S.st.y)))
      (fun i => by rw [hϖ]; exact h_step_hyp_2664 (ArtinDedekindLSeries.Filter.injAbsDef_2 i)))
    refine artin_galois_subset_lem_36 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : MatrixLinearExpansionNs (ArtinDedekindLSeries.Filter.convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
      (ArtinDedekindLSeries.Filter.convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (3 * (4 * (r * Real.sqrt (r + 1) * combinatoricsGraphDef_556) + 2 / (2 / 5 * h))) := by
    have h0 := MatrixLinearExpansionNs.smul 3 (MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem ArtinDedekindLSeries.Filter.inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) h_lt_hyp_78 (Fintype.card σ₀ * R₀) val_fld_5684)
    refine artin_galois_subset_lem_36 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c h_mem_hyp_3966 Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn h_step_hyp_33998 h_step_hyp_56632 coeff_ne_zero_of_val_lem q q' h_step_hyp_62604 h_log_le_hyp_1080 hq' J J₀ R₀
    h_le_hyp_7686 h_le_hyp_446
  have hch := convex_measure_eq_lem_3854 h1 (convex_measure_eq_lem_3854 h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := MatrixLinearExpansionNs.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [CombinatoricsGraphNs504.combinatorics_graph_eq_lem_3838, inv_mul_cancel₀ hr0, CombinatoricsGraphNs504.sqrt_le_lem_136] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : ZmodLogZmodStruct w sc q' ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η),
      ζ.toConvexMeasureNs1988 = (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988 ∧ ConvexMeasureNs1482.AbsZmodStruct2 ζ := fun α => ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 h_step_hyp_56632 h_log_le_hyp_680 (J₀ α)
  choose ζ h_eq_hyp_6514 h_le_hyp_2622 using hζ
  refine ⟨ζ, h_le_hyp_2622, ?_⟩
  have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    congr 1
    funext α
    exact h_eq_hyp_6514 α
  rw [hpi]
  refine artin_galois_subset_lem_36 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h_card_hyp_100)
  have core_arithmetic_eq_lem_1284 : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have h_le_hyp_11036 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_mem_hyp_3216 : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_5100 : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le val_fld_2864 (by linarith)) h_mem_hyp_3216
  have h_le_hyp_5688 : 0 < Θ ^ A := Real.rpow_pos_of_pos h_le_hyp_6660 A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (prop_fld_1586 _ h_step_hyp_34548) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul h_le_hyp_6660.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have val_fld_2980 : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add h_le_hyp_6660, Real.rpow_one]
  have val_fld_5760 : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h_le_hyp_4388 h_le_hyp_5688.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg val_fld_2864.le, Real.rpow_neg h_le_hyp_6660.le]
    have val_fld_5458 : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos val_fld_2864 _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) val_fld_5760
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add h_le_hyp_6660, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_le_hyp_4388
    have core_arithmetic_eq_lem_23628 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_hyp_6660 _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 core_arithmetic_eq_lem_23628.le
    linarith
  have h_le_hyp_6666 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have key := CombinatoricsGraphNs504.exp_le_lem_402 (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) h_le_hyp_11036 h_le_hyp_8496 (by linarith) hε0 h_le_hyp_1724 hs1 core_arithmetic_eq_lem_1284
    val_fld_2864 infPlaceFinPlaceDiscrDef hu h_mem_hyp_3216 h_le_hyp_5100 hτ hv₁ h_le_hyp_6666
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3816
