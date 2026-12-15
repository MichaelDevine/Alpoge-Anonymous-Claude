module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.CoreArithmeticNs872LogLe214
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs1014LogExp
public import Proofs.CoreArithmetic.CoreArithmeticNs3320SqrtLe64
public import Proofs.CoreArithmetic.CoreArithmeticNs3320CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs3320CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs1014

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

theorem log_card_le_lem_254 : ∀ c₀ : ℕ, ∃ h_step_hyp_17068 : ℕ, ∀ MatrixLinearNs650 : ℝ, 0 < MatrixLinearNs650 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → ConvexMeasureNs1968 η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ MatrixLinearNs650 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 ∧ 2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + ConvexMeasureNs1482.tendstoDef sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) ∧ (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, sumIntegralDef_12 sc.n ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))).convex_measure_eq_lem_2594 h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, sumIntegralDef_12 sc.n ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))).convex_measure_eq_lem_2594 h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))) η m 0 (logDef_38 η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun MatrixLinearNs650 hKc => ⟨70 + 2 * Real.sqrt MatrixLinearNs650, by linarith [Real.sqrt_nonneg MatrixLinearNs650], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt MatrixLinearNs650⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn val_fld_6544 prop_fld_2202 hmn h_le_hyp_860 hgm h_step_hyp_19976 h_le_hyp_5418 h_step_hyp_44056 h_step_hyp_57702
    h_step_hyp_57970 h_ne_zero_hyp_1520 hD h_eq_hyp_3928 hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644
  subst hsn
  have h_step_hyp_37598 : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have h_le_hyp_15204 : 1000 * Real.sqrt MatrixLinearNs650 ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := val_fld_6544.ge
  have prop_fld_1586 := val_fld_6544.pow_le
  have h_lt_hyp_1032 := val_fld_6544.coeff_eq_lem_930
  have h_le_hyp_13692 : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans prop_fld_1586
  have val_fld_5822 : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans h_le_hyp_13692
  have val_fld_2864 : 0 < sc.T := by linarith
  have hh := hSE.prop_fld_1688
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hh
  have h_log_le_hyp_298 : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log val_fld_2864 ?_) val_fld_6544.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.inj_le_lem_42
    have := val_fld_6544.prop_fld_2204
    omega
  have h_step_hyp_16180 : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.artin_galois_le_lem_1846 (by positivity)
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.inj_le_lem_42
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have h_le_hyp_9268 : 1 ≤ side := by
    by_contra hs
    have h_step_hyp_21172 : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [h_step_hyp_21172, Real.zero_rpow (by norm_num)] at h_ne_zero_hyp_1520
    linarith
  have matrix_linear_eq_lem_13028 : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast h_le_hyp_9268)
  have h_step_hyp_21172 : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans matrix_linear_eq_lem_13028
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans h_le_hyp_5418
  set S : ℝ := ∑ i : σ₀, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))) η m 0 (logDef_38 η) with h_step_hyp_43226
  have hwt : ∀ i : σ₀, 0 ≤ AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))) η m 0 (logDef_38 η) ∧
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))) η m 0 (logDef_38 η) ≤ m := fun i =>
    ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.convex_measure_le_lem_2490 h_lt_hyp_1032 (val_fld_6544.convex_measure_le_lem_2342.trans (by norm_num)) fun j k => by
      simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have h_sum_hyp_174 : ∑ i : σ₀, sumIntegralDef_12 sc.n ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))).convex_measure_eq_lem_2594 h η) = h * S := by
    rw [h_step_hyp_43226, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.convex_measure_eq_lem_1684 (by linarith) h_lt_hyp_1032 hmn
      (log_prop_of_exp_lem h_lt_hyp_1032 (hgm _) (h_le_hyp_860 _))
  have val_fld_1682 : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_log_le_hyp_540 : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_card_eq_hyp_32 : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have h_card_eq_hyp_26 : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_card_eq_hyp_24 : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_log_le_hyp_540, ← Finset.sum_mul, h_sum_hyp_174, h_card_eq_hyp_32, h_card_eq_hyp_26, h_card_eq_hyp_24]
  simp only [ConvexMeasureNs1482.tendstoDef]
  have MatrixLinearNs922 := CoreArithmeticNs3320.sqrt_le_lem_64 (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) h_step_hyp_37598 h_le_hyp_13692 hΘ prop_fld_1586 hh hN1 h_step_hyp_44056
    val_fld_6544.names h_log_le_hyp_298 h_step_hyp_57702 h_le_hyp_8126 hD h_eq_hyp_3928 hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958
  have PB := CoreArithmeticNs3320.core_arithmetic_prop_of_log_lem_22 (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt MatrixLinearNs650)
    h_step_hyp_37598 hc₀ h_le_hyp_13692 hΘ prop_fld_1586 hh hN1 h_step_hyp_44056 hM1 val_fld_6544.names matrix_linear_eq_lem_13028 h_step_hyp_57702 h_le_hyp_8126 prop_fld_2202 hD h_eq_hyp_3928 hε0 prop_fld_734 hS0 hSM
    (by linarith [Real.sqrt_nonneg MatrixLinearNs650])
  have TensorLiouvilleNs122 := CoreArithmeticNs3320.log_sqrt_le_lem_14 (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt MatrixLinearNs650) h_step_hyp_37598 h_le_hyp_13692 hΘ prop_fld_1586 hN1 val_fld_6544.names hM₁ hKc h_step_hyp_19976 h_log_le_hyp_298 hε0 hδ
    (by linarith [Real.sqrt_nonneg MatrixLinearNs650]) (by linarith [Real.sqrt_nonneg MatrixLinearNs650]) h_le_hyp_15204
  exact ⟨MatrixLinearNs922.1, MatrixLinearNs922.2.1, MatrixLinearNs922.2.2.1, MatrixLinearNs922.2.2.2.1, PB.1, PB.2, TensorLiouvilleNs122.1, MatrixLinearNs922.2.2.2.2.1, TensorLiouvilleNs122.2.1, TensorLiouvilleNs122.2.2,
    MatrixLinearNs922.2.2.2.2.2.1, h_step_hyp_21172, MatrixLinearNs922.2.2.2.2.2.2⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs1014
