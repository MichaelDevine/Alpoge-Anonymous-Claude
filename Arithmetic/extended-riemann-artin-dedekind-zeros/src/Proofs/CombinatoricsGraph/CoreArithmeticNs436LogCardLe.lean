module

public import Proofs.CoreArithmetic.CoreArithmeticNs436MatrixLinearNs104
public import Proofs.CombinatoricsGraph.CoreArithmeticNs436CombinatoricsGraph344
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.CoreArithmeticNs1766ConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs56CardEq242
public import Proofs.ConvexMeasure.CoreArithmeticNs872LogLe214
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs1030CoreArithmeticEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_254 : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → AbelianHeightsNs136) (D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ h_eq_hyp_7248 ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → h_eq_hyp_7248 = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ h_eq_hyp_7248 ∧ h_eq_hyp_7248 ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, sumIntegralDef_12 sc.n (combinatoricsGraphDef_110 h η a (Sum.inr i)) *
          (Real.log (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ CoreArithmeticNs3798 ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, sumIntegralDef_12 sc.n (combinatoricsGraphDef_110 h η a (Sum.inr i)) *
          (Real.log (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, AbelianHeightsNs136.wt (coreArithmeticDef_464 (a α) (1 / 2)) η m 0 (logDef_38 η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      h_eq_hyp_7248 + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * h_step_hyp_51048 + 2 * (2 * Θ) ^ 10 ≤ C * N' * (h_step_hyp_51048 + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em hH q' hq' R₀ D₀ h_eq_hyp_7248 ε
    hR₀ h_eq_hyp_3386 h_step_hyp_55278 hε
  subst hR₀ h_eq_hyp_3386 h_step_hyp_55278 hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have h_step_hyp_41782 : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_7092 : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have norm_le_lem_26 : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have h_eq_hyp_7612 : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_7092).trans hS.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by norm_num)) h_eq_hyp_7612
  have h_le_hyp_2042 : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) h_eq_hyp_7612
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ h_le_hyp_10286) hH.convex_measure_le_lem_1188
  have hP :=
    CoreArithmeticNs1766.convex_measure_le_lem_768 h_le_hyp_13692 h_le_hyp_4388 h_eq_hyp_7612 hN1 hH.exp_le_lem_612 hH.prop_fld_1642 hH.core_arithmetic_le_lem_2186
  clear h_eq_hyp_7612 h_le_hyp_7092
  have h_mem_hyp_1064 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega : 8 ≤ c)).trans hH.prime_val_lt_lem_2.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_mem_hyp_1064
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_log_hyp_176 : Real.log (h * sc.T) ≤ Θ := hS.hT
  have h_log_le_hyp_514 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_le_hyp_4734
  have h_norm_hyp_30 : Real.log sc.T ≤ Θ := (Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740)).trans h_log_hyp_176
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_898 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.log_le_lem_1206.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.coreArithmeticDef_1150]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_step_hyp_24474 : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have val_fld_4070 : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.combinatorics_graph_le_lem_680
  have h_le_hyp_11728 : (eq : ℝ) * Real.log 2 ≤ Θ := hH.log_le_fld_12
  have he0 := hH.convex_measure_le_lem_1218
  have he1 := hH.tot_deg_le_lem_36
  have h_le_hyp_1724 := hH.prop_fld_1642
  have h_le_hyp_12578 : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have h_sqrt_le_hyp_74 : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have h_sqrt_hyp_4 : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt val_fld_4070
    have h2 := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_74 h_le_hyp_12578
    linarith
  have h_le_hyp_5096 : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left h_le_hyp_6660 h_le_hyp_10286
  have h_step_hyp_56404 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have h_sqrt_le_hyp_66 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h_le_hyp_8026 : 0 ≤ 1 / sc.T := by positivity
  have h_le_hyp_7884 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_lt_hyp_1008 : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left h_le_hyp_1724 h_sqrt_le_hyp_74
  have h_le_hyp_1830 : o ≤ 1 := by linarith [hP.2.2.1]
  have h_sqrt_hyp_36 : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) h_step_hyp_24474 core_arithmetic_exists_lem_758 (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have h_sqrt_le_hyp_100 : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) schemes_curves_mem_lem_272)
    rwa [Real.sqrt_one] at this
  have h_step_hyp_14068 : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) h_norm_hyp_30 h_ne_zero_hyp_1346
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have h_eq_hyp_6070 : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := CombinatoricsGraphNs56.sqrt_card_le_lem_8 (σ := σ) (N := N') h_step_hyp_24474 h_le_hyp_10286
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) h_norm_hyp_30 h_ne_zero_hyp_1346
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg h_le_hyp_6660 h_le_hyp_12578)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have h_sqrt_le_hyp_114 : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) h_le_hyp_12578
  have h_step_hyp_17742 : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg h_le_hyp_6660 13) h_le_hyp_12578]
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_le_hyp_9892 : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.val_fld_1820
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have h_step_hyp_38076 : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_le_hyp_9892 (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have h_matrix_eq_hyp_12 : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h_le_hyp_4534 : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul h_le_hyp_1174 (pow_le_pow_left₀ h_ne_zero_hyp_604 h_le_hyp_11728 2) (sq_nonneg _) h_le_hyp_6660
  have h_step_hyp_6990 : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ val_fld_2864]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast norm_le_lem_26) h_log_le_hyp_514).trans hH.log_fld
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) core_arithmetic_le_lem_1142
    linarith
  have h_ne_zero_hyp_1368 : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have h_le_hyp_12562 : η ≤ 1 / 10 ^ 4 := by
    have := hS.convex_measure_le_lem_2342
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ AbelianHeightsNs136.wt (coreArithmeticDef_464 (a i) (1 / 2)) η m 0 (logDef_38 η) ∧
      AbelianHeightsNs136.wt (coreArithmeticDef_464 (a i) (1 / 2)) η m 0 (logDef_38 η) ≤ m := fun i =>
    ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.convex_measure_le_lem_2490 hS.coeff_eq_lem_930 h_le_hyp_12562 fun j k => (min_le_left _ _).trans ((hH.core_arithmetic_le_lem_1480 i).2.1 j k)
  have h_le_hyp_8890 : m ≤ sc.n := by exact_mod_cast hmn
  have h_sum_hyp_174 : ∀ i, sumIntegralDef_12 sc.n (combinatoricsGraphDef_110 h η a (Sum.inr i)) =
      h * AbelianHeightsNs136.wt (coreArithmeticDef_464 (a i) (1 / 2)) η m 0 (logDef_38 η) := fun i =>
    ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.convex_measure_eq_lem_1684 infPlaceFinPlaceDiscrDef hS.coeff_eq_lem_930 h_le_hyp_8890 (CombinatoricsGraphNs678.CoreArithmeticNs1030.core_arithmetic_eq_lem_20344 (hH.core_arithmetic_le_lem_1480 i) (1 / 2))
  have hlq : ∀ i, Real.log (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_step_hyp_14350 : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * AbelianHeightsNs136.wt (coreArithmeticDef_464 (a i) (1 / 2)) η m 0 (logDef_38 η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * AbelianHeightsNs136.wt (coreArithmeticDef_464 (a i) (1 / 2)) η m 0 (logDef_38 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA h_ne_zero_hyp_1368 core_arithmetic_le_lem_1142
    have a3 := mul_le_mul_of_nonneg_left a2 infPlaceFinPlaceDiscrDef.le
    linarith
  have h_step_hyp_6654 : h * (∑ α, AbelianHeightsNs136.wt (coreArithmeticDef_464 (a α) (1 / 2)) η m 0 (logDef_38 η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * AbelianHeightsNs136.wt (coreArithmeticDef_464 (a i) (1 / 2)) η m 0 (logDef_38 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have h_eq_hyp_3068 := mul_le_mul_of_nonneg_left h_step_hyp_6654 val_fld_4070
  have h_prod_ne_zero_hyp_6 : 0 ≤ N' * (h * (∑ α, AbelianHeightsNs136.wt (coreArithmeticDef_464 (a α) (1 / 2)) η m 0 (logDef_38 η)) * (eq * Real.log 2)) :=
    mul_nonneg val_fld_4070 (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le (Finset.sum_nonneg fun i _ => (hW i).1)) h_ne_zero_hyp_604)
  obtain ⟨h_le_hyp_1528, h_step_hyp_54562, h_step_hyp_2734, h_step_hyp_4972⟩ := CombinatoricsGraphNs56.combinatorics_graph_le_lem_2492 h_le_hyp_13692 prop_fld_1586 h_mem_hyp_1064
  have h_log_hyp_528 : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_log_hyp_176 (pow_nonneg val_fld_2864.le 5)
    linarith
  have h_log_hyp_36 : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_log_hyp_176 (pow_nonneg val_fld_2864.le 6)
    linarith
  have h_log_le_hyp_880 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ h_le_hyp_4734)
  have h_le_hyp_10810 : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 9
    norm_num at this
    linarith
  have h_step_hyp_29098 : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_le_hyp_10810 (by positivity)
  have h_eq_hyp_3928 := hH.log_le_lem_1554
  have hD0 := hH.convex_measure_eq_zero_lem_348
  have h_le_hyp_13218 : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right h_step_hyp_24474 val_fld_4070
  have h_le_hyp_3078 : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 hN1
  have h_eq_hyp_7946 := mul_le_mul_of_nonneg_right hP.2.1 infPlaceFinPlaceDiscrDef.le
  have h_card_le_hyp_248 : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul h_step_hyp_24474 (pow_le_pow_left₀ core_arithmetic_le_lem_1142 h_le_hyp_1174 2) (sq_nonneg _) h_le_hyp_6660
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    linarith
  have h_card_le_hyp_158 : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left h_card_le_hyp_248 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) val_fld_4070) infPlaceFinPlaceDiscrDef.le)
    linarith
  have h_le_hyp_10534 : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) infPlaceFinPlaceDiscrDef.le
  have h_step_hyp_16114 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 h_le_hyp_4534 (mul_nonneg core_arithmetic_le_lem_1142 (sq_nonneg _)) (by norm_num)
    have core_arithmetic_eq_lem_23628 : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul h_le_hyp_4388 (pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 2) (by norm_num) h_le_hyp_6660
      norm_num at this
      linarith
    linarith
  have h_step_hyp_9934 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left h_step_hyp_16114 h_le_hyp_10534
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_13218 (by norm_num)) infPlaceFinPlaceDiscrDef.le)
        (by positivity)
    linarith
  have h_step_hyp_30984 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have h_eq_hyp_1762 := mul_le_mul_of_nonneg_left h_step_hyp_30984 h_le_hyp_10534
  have h_le_hyp_2700 : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by norm_num)).trans h_mem_hyp_1064
  have h_le_hyp_7914 : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have matrix_linear_mem_lem_1776 : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le core_arithmetic_exists_lem_758) val_fld_4070) (sq_nonneg _)
  have matrix_linear_ne_zero_lem_38 : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le core_arithmetic_exists_lem_758) val_fld_4070) (mul_nonneg (mul_nonneg he0 core_arithmetic_le_lem_1142) (sq_nonneg _))
  have matrix_linear_mem_lem_616 : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le h_le_hyp_3078
  have h_eq_hyp_8466 : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right h_step_hyp_41782 (mul_nonneg (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le core_arithmetic_exists_lem_758) val_fld_4070)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 core_arithmetic_le_lem_1142) (sq_nonneg _))) zero_le_one))
  have h_le_hyp_8768 : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (le_trans (by norm_num) h_step_hyp_41782 : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have h_le_hyp_15294 : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg h_le_hyp_6660 _
  have h_le_hyp_2356 : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.combinatorics_graph_iff_lem_524]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_le_hyp_10286
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left val_fld_4070 (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.prop_fld_898]) hH.combinatorics_graph_iff_lem_524 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    linarith [hH.convex_measure_le_lem_1188]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h_sqrt_le_hyp_74 (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 h_log_le_hyp_898 zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, h_step_hyp_14068, h_sqrt_le_hyp_114, mul_nonneg (pow_nonneg h_le_hyp_6660 13) h_le_hyp_12578]
  · have := mul_nonneg val_fld_4070 hD0
    have := mul_nonneg (pow_nonneg val_fld_2864.le 5) h_log_le_hyp_880
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg h_le_hyp_12578 h_le_hyp_1724) h_le_hyp_8026
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ val_fld_2864]
      linarith
    linarith
  · linarith [hP.1, h_step_hyp_17742]
  · exact h_le_hyp_4734
  · simp only [h_sum_hyp_174, hlq, h_step_hyp_14350]
    rw [CombinatoricsGraphNs56.card_eq_lem_242]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.val_fld_872]
    have h1 := mul_le_mul h_step_hyp_24474 h_le_hyp_11728 h_ne_zero_hyp_604 h_le_hyp_6660
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact CombinatoricsGraphNs56.sqrt_card_sum_le_lem_8 val_fld_2864 he0
  · simp only [h_sum_hyp_174, hlq, h_step_hyp_14350]
    rw [CombinatoricsGraphNs56.card_eq_lem_242]
    linarith
  · have core_arithmetic_le_lem_4728 : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left h_sqrt_hyp_4 (pow_nonneg h_le_hyp_6660 13)
    have core_arithmetic_le_lem_2850 : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right h_le_hyp_2356 (mul_nonneg (pow_nonneg h_le_hyp_6660 13) val_fld_4070)
    have core_arithmetic_le_lem_3670 : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) val_fld_4070
    have core_arithmetic_le_lem_3792 : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right h_le_hyp_8768 val_fld_4070
    have core_arithmetic_le_lem_5312 : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans h_le_hyp_4388 (le_self_pow₀ h_le_hyp_10286 (by norm_num))) (le_mul_of_one_le_right (pow_nonneg h_le_hyp_6660 _) hN1)
    have core_arithmetic_le_lem_5848 : 1 / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      exact val_fld_5822
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [h_sum_hyp_8]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (h_step_hyp_56404.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left h_step_hyp_56404 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact CombinatoricsGraphNs56.sqrt_card_sum_le_lem val_fld_2864 key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 h_step_hyp_56404 h_sqrt_le_hyp_66 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h_step_hyp_56404 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := CombinatoricsGraphNs56.sqrt_card_sum_le_lem (σ := σ) (N := N') val_fld_2864 key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have core_arithmetic_eq_lem_23628 : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (pow_nonneg h_le_hyp_6660 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left h_le_hyp_15294 h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg val_fld_4070 hH.prop_fld_642)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg val_fld_4070 hH.prop_fld_1982)
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
