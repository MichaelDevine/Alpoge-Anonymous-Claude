module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs872CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs436CombinatoricsGraph344
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesExpIntegralLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasure508
public import Proofs.CoreArithmetic.CoreArithmeticNs1256CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs54

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def IsZmodPropPred16 (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def IsZmodPropPred8 (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : ConvexMeasureNs1988 w (Box q)) :
    ConvexMeasureNs1988 w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  PolynomialRingsNs52.tensorLiouvilleDef_10 (IsZmodPropPred16 N q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred16 N q)) (convexMeasureDef_450 N y)

theorem sqrt_card_sum_eq_lem_2 (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem combinatorics_graph_le_lem_1730 {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have core_arithmetic_eq_lem_23628 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem core_arithmetic_eventually_lem_2 {n M Θ ε o L : ℝ} (core_arithmetic_le_lem_1142 : 0 ≤ n) (prop_fld_1538 : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have h_step_hyp_40234 : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have h_le_hyp_13140 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have matrix_linear_eq_lem_2406 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have h_ne_zero_hyp_1470 : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) h_step_hyp_40234 h_le_hyp_13140 (by linarith)
  have h_step_hyp_34306 : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1470 (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, matrix_linear_eq_lem_2406, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL h_le_hyp_4022 (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem finrank_nat_deg_le_lem_6 {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (infPlaceFinPlaceDiscrDef : 0 ≤ h) (val_fld_2864 : 0 ≤ T) (h_step_hyp_44056 : N ≤ T) (h_eq_hyp_6942 : D ≤ h * Θ)
    (h_eq_hyp_32 : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_step_hyp_44056 h_eq_hyp_6942 hD0 val_fld_2864) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left h_eq_hyp_32 (mul_nonneg val_fld_2864 infPlaceFinPlaceDiscrDef)
    _ = h * T ^ 2 := by ring

theorem polynomial_rings_le_lem {h T Θ : ℝ} (val_fld_5822 : 1 ≤ T) (hh : T ^ 10 ≤ h) (h_mem_hyp_2814 : Real.log (h * T) ≤ Θ)
    (h_ne_zero_hyp_832 : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have val_fld_2864 : 0 < T := by linarith
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 _) hh
  have h_log_hyp_372 : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) val_fld_2864.ne']
    linarith
  have core_arithmetic_eq_lem_23628 : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left h_log_hyp_372 (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := core_arithmetic_eq_lem_23628.trans hh

theorem combinatorics_graph_prop_of_sqrt_card_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → AbelianHeightsNs136}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : AbelianHeightsNs16 w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (h_lt_hyp_1032 : 0 ≤ η) (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η P α))
    (h_step_hyp_23306 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)
      (η * Real.sqrt (Fintype.card τ)))
    (X : towerBound → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : MatrixLinearNs1134 X) :
    dist ((IsZmodPropPred8 N s.y).Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : towerBound → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : MatrixLinearNs1134 V :=
    convex_measure_eq_lem_5558 (inj_eq_lem_28 N (q := q)) _
      (convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred16 N q)) X hX)
  have h1 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => s.y).Y V)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    MatrixLinearExpansionNs.coreArithmeticDef_34 (fun _ : Fin N => s.sum_ne_zero_of_abs_lem) V hV
  have h2 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y V)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    MatrixLinearExpansionNs.coreArithmeticDef_34 (fun _ : Fin N => h_step_hyp_23306) V hV
  have h3 := CoreArithmeticNs1256.core_arithmetic_eq_of_zmod_lem_12 N J X hX
  rw [sqrt_card_sum_eq_lem_2 N _ hε0] at h1
  rw [sqrt_card_sum_eq_lem_2 N _ h_lt_hyp_1032] at h2
  change dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => s.y).Y V)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y V)
  rw [dist_comm ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_128 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → AbelianHeightsNs136} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      WittSubspaceNs42 (IsZmodPropPred8 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η P α)) (X : towerBound → ∀ k : τ × Fin N, ZMod (q k.1)), MatrixLinearNs1134 X →
        dist ((IsZmodPropPred8 N s.y).Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, TensorLiouvilleNs16 s.y S Λ em → TensorLiouvilleNs16 (IsZmodPropPred8 N s.y) S (N * Λ) (N * em) := by
  obtain ⟨h_step_hyp_53090, C₁, ArtinGaloisNs2926, -, Hn⟩ := sqrt_le_of_log_card_lem hH
  obtain ⟨h_step_hyp_60790, C₂, MatrixLinearNs730, -, h_step_hyp_14230⟩ := log_card_le_lem_198 hH
  obtain ⟨h_step_hyp_46334, IsDiffOnDiffNormMemPred⟩ := core_arithmetic_le_lem_4942 10
  refine ⟨max h_step_hyp_53090 (max h_step_hyp_60790 h_step_hyp_46334), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, h_step_hyp_32478⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_step_hyp_53908⟩ := h_step_hyp_14230 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_hyp_39720⟩ := IsDiffOnDiffNormMemPred ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP h_le_hyp_11728 h_step_hyp_14068 h_step_hyp_12692 hD0 h_eq_hyp_6942 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 h_le_hyp_13366 h_step_hyp_44056 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have norm_le_lem_26 : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have h_eq_hyp_1426 : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have val_fld_5610 : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have val_fld_1540 : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have val_fld_1626 : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := MatrixLinearNs1402.mono hx hc1 val_fld_5610 le_rfl hS
  have h_le_hyp_4488 := MatrixLinearNs1402.mono hx norm_le_lem_26 val_fld_1540 le_rfl hS
  have h_finite_hyp_88 := MatrixLinearNs1402.mono hx hc3 val_fld_1626 le_rfl hS
  obtain ⟨-, -, -, h_step_hyp_57794, h_le_hyp_11400, env, hr, -, -, h_eq_hyp_1070⟩ := h_step_hyp_39720 hx h_finite_hyp_88
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hS.prop_fld_430
  have h_card_le_hyp_364 : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have h_le_hyp_9316 : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 h_eq_hyp_1426).trans hS.step.pow_le
  have h_le_hyp_12320 : Θ ≤ Θ ^ 7 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have h_eq_hyp_32 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (combinatorics_graph_le_lem_1730 h_le_hyp_4388).trans h_le_hyp_9316
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_le_hyp_50 : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_lt_hyp_1494 : Real.log sc.T ≤ Θ := env.log_le_lem_1572.trans h_le_hyp_1522
  have hTY : sc.T ≤ sc.Y := by
    have h_step_hyp_36452 : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_1070
      nlinarith
    linarith
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := h_log_le_hyp_50.trans (Real.log_le_log val_fld_2864 hTY)
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left h_log_hyp_74 (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.log_le_fld_74]
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 _) h_eq_hyp_1070
  have h_le_hyp_11530 : o ≤ 1 := h_le_hyp_14604.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  have h_le_hyp_2288 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have log_le_fld_16 : (N : ℝ) ≤ sc.T := h_step_hyp_44056.trans h_le_hyp_2288
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => combinatorics_graph_prop_of_sqrt_card_lem_2 N s hε0 hS.val_fld_6058.le J (h_step_hyp_53908 hx h_le_hyp_4488 hmn hP h_le_hyp_11728 J s.ζ) X hX, ?_⟩
  ·
    have h_step_hyp_16176 := h_step_hyp_32478 (q := q) hx hSn hmn hP h_le_hyp_11728 h_le_hyp_1724 h_le_hyp_14604 hε0 s
    have h_le_hyp_8874 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have h_eq_hyp_3928 : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := finrank_nat_deg_le_lem_6 hD0 infPlaceFinPlaceDiscrDef.le val_fld_2864.le log_le_fld_16 h_eq_hyp_6942 h_eq_hyp_32
    have h_mem_hyp_1210 : R ^ 2 ≤ N := (pow_le_pow_left₀ h_step_hyp_14068 h_step_hyp_12692 2).trans h_le_hyp_13366
    have hRT : R ≤ sc.T := by linarith
    have h_step_hyp_56674 := log_sqrt_eq_lem_2 hr hRT log_le_fld_16 h_eq_hyp_3928 s.rat h_step_hyp_16176 h_mem_hyp_1210 h_le_hyp_8874
    have h_le_hyp_5416 := convex_measure_prop_lem_496 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred16 N q))
      (convex_measure_prop_lem_496 (inj_eq_lem_28 N (q := q)) h_step_hyp_56674)
    refine witt_subspace_prop_lem_1006 h_le_hyp_5416 ?_ ?_ le_rfl
    · have h_eq_hyp_322 := core_arithmetic_eventually_lem_2 (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) h_le_hyp_4388 h_le_hyp_1174 h_card_le_hyp_364 hε0 prop_fld_734
        h_le_hyp_1724 h_le_hyp_11530 (by linarith) h_lt_hyp_1494
      have val_fld_4070 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left h_eq_hyp_322 val_fld_4070
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := polynomial_rings_le_lem val_fld_5822 h_eq_hyp_1070 (hS.hT.trans h_le_hyp_1522) h_lt_hyp_1494 (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact convex_measure_prop_lem_1650 _ (convex_measure_prop_lem_1650 _ (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584.convex_measure_prop_lem_508 (N := N) (F := fun _ => s.y) fun _ => hm))

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs54

end
