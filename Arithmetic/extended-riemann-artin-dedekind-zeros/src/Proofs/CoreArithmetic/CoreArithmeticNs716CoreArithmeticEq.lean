module

public import Proofs.CoreArithmetic.CoreArithmeticNs716CoreArithmeticStruct472
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs3554CoreArithmetic2068
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.ConvexMeasure.CoreArithmeticNs2200FlatConvexMeasureMem
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

open ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3554

set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_zero_lem_270 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → ConvexMeasureNs1968 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    IsConvexMeasurePropPred38 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : AbelianHeightsNs16 w sc h η (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_552 f α)) (fun _ : ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ => 2 ^ side)
        (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5),
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_552 f α)).convex_measure_eq_lem_2594 h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + ConvexMeasureNs1482.tendstoDef sc 5) := by
  obtain ⟨h_step_hyp_53090, h_step_hyp_494⟩ := CoreArithmeticNs2200.log_exp_le_lem_186 hH
  refine ⟨max h_step_hyp_53090 20, fun ce hce => ?_⟩
  obtain ⟨cS, h_mem_hyp_1054⟩ := h_step_hyp_494 ce (le_trans (le_max_left _ _) hce)
  clear h_step_hyp_494
  have h_le_hyp_3372 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have abs_eq_lem_1044 : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have h_mem_hyp_1532 : cS ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_15204 : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) abs_eq_lem_1044
  have h_le_hyp_10694 : 3000 ≤ c := le_trans (Nat.le_add_right _ _) abs_eq_lem_1044
  clear hc abs_eq_lem_1044
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ h_step_hyp_62178 _hn h_step_hyp_55878 h_step_hyp_43828 hrm h_step_hyp_1068 h_step_hyp_28670 hfm hN h_step_hyp_44056
    he₀ h_step_hyp_57970 h_step_hyp_17192 h_step_hyp_28678 h_step_hyp_50936 hD hρ hε0 h_step_hyp_11770 h_step_hyp_41298 h_step_hyp_3948 hδ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_41950
  obtain ⟨S, hA⟩ := h_step_hyp_41950
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_norm_hyp_30 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hΘ : (100 : ℝ) ≤ Θ := h_step_hyp_55878.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ c ≤ sc.T := h_step_hyp_55878.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := (le_self_pow₀ h_le_hyp_10286 (ne_of_gt (lt_of_lt_of_le (by norm_num) h_le_hyp_10694))).trans h_eq_hyp_7168
  have h_le_hyp_3790 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (le_trans (by norm_num) h_le_hyp_10694)).trans h_eq_hyp_7168
  have h_log_hyp_348 : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ h_le_hyp_10286 hk)).trans h_eq_hyp_7168
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (h_log_hyp_348 5 (le_trans (by norm_num) h_le_hyp_10694))
  have h_le_hyp_12366 : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (h_log_hyp_348 5 (le_trans (by norm_num) h_le_hyp_10694))
  have h_le_hyp_264 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := h_log_hyp_348 2500 (le_trans (by norm_num) h_le_hyp_10694)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ val_fld_5822 (le_trans (by norm_num) h_le_hyp_10694)).trans h_step_hyp_62178.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_hyp_10286) hN
  have h_step_hyp_16328 : (N : ℝ) ≤ sc.T := by
    refine h_step_hyp_44056.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_9928 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, h_step_hyp_36694⟩ := core_arithmetic_le_lem_662 (K := 30 + 20000 * (cS + 30)) hΘ h_eq_hyp_7168 h_le_hyp_15204 (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear h_le_hyp_15204
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' h_step_hyp_36694
  have hu1 : (1 : ℝ) ≤ u := h_le_hyp_10286.trans h_step_hyp_36694
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_log_height_hyp_12 : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow val_fld_2864]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_step_hyp_98 : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := h_step_hyp_55878.coreArithmeticDef_1150
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left h_log_height_hyp_12 (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at val_fld_4958
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at polynomial_rings_le_lem_644
    linarith
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    unfold ConvexMeasureNs1482.IsTendstoEqPred20
    refine ⟨h_le_hyp_264, ?_, ?_⟩
    · rw [hu2]
      linarith [h_le_hyp_15186, h_step_hyp_36694, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [h_step_hyp_62178.polynomial_rings_iff_lem_178]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg val_fld_2864.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  clear h_le_hyp_264
  have hSup := h_mem_hyp_1054 c h_mem_hyp_1532 B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) h_step_hyp_62178 h_step_hyp_56632 h_step_hyp_55878.coeff_eq_lem_930
    (by linarith [h_step_hyp_55878.convex_measure_le_lem_2342]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact val_fld_5822)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact h_step_hyp_62178.prop_fld_1580)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact val_fld_5822)
    (by simp only [sub_self, Int.cast_zero]; exact val_fld_2864.le) (Nat.zero_le _) le_rfl le_rfl
  clear h_mem_hyp_1054
  have witt_subspace_eq_zero_lem_174 : ∀ b : Λ, convexMeasureDef_310 m f (coreArithmeticDef_2068 hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [convexMeasureDef_310, AbelianHeightsNs136.IsCoreArithmeticLtPred22, convexMeasureDef_848, coreArithmeticDef_2068, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have h_step_hyp_2238 : ∀ b : Λ, (convexMeasureDef_310 m f (coreArithmeticDef_2068 hrm (Sum.inr b))).ConvexMeasureSitesNs2 0 0 0 := by
    intro b
    rw [witt_subspace_eq_zero_lem_174 b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := card_eq_lem_90 (Λ := Λ) hrm
  have h_le_hyp_7142 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h_eq_hyp_352 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_card_eq_hyp_18 : (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have h_eq_hyp_4880 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) ≤ 4 := by
    rw [h_eq_hyp_352, h_card_eq_hyp_18, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have h_sqrt_hyp_22 : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [h_eq_hyp_4880]⟩
  have h_step_hyp_34550 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), h_eq_hyp_352, h_card_eq_hyp_18]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := h_step_hyp_55878.names
  have h_sqrt_le_hyp_26 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have h_step_hyp_14068 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left h_sqrt_le_hyp_26 (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have h_eq_hyp_7790 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ val_fld_5822
  have h_le_hyp_13786 : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 h_le_hyp_1528)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_hyp_26740 (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_10404 : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 h_eq_hyp_7790
  have h_card_lt_hyp : PolynomialRingsNs52.ConvexMeasureStruct30 (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, h_le_hyp_1528, ?_, ?_, le_rfl, by rw [div_le_one val_fld_2864]; exact val_fld_5822, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ val_fld_5822 (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le h_le_hyp_13786 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 (le_trans (by norm_num) h_le_hyp_10694)
        _ ≤ sc.ω.Λ := h_step_hyp_62178.prop_fld_1558
  have h_sqrt_hyp_10 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have h_step_hyp_48100 : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans h_le_hyp_3790
    exact h_step_hyp_14068.trans h_step_hyp_48100
  have h_eq_zero_hyp_150 : (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have h_prod_le_hyp_10 : (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have h_tendsto_hyp_12 : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 h_le_hyp_13786
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [h_step_hyp_55878.hT]
    have h_eq_hyp_32 : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.artin_galois_le_lem_1846) val_fld_2864.le]
    have val_fld_4070 : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ val_fld_4070]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) h_step_hyp_16328 (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have polynomial_rings_eq_lem_1442 : ∀ b : Λ, convexMeasureDef_632 m (fun s => if s = 0 then e₀ else side) (coreArithmeticDef_2068 hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [convexMeasureDef_632, coreArithmeticDef_2068]
  have h_log_hyp_70 : ∀ b : Λ,
      Real.log (convexMeasureDef_632 m (fun s => if s = 0 then e₀ else side) (coreArithmeticDef_2068 hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [polynomial_rings_eq_lem_1442 b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast h_step_hyp_55878.prop_fld_2204
  have h_step_hyp_18722 : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg h_le_hyp_9928 h_norm_hyp_30]) (by linarith [mul_nonneg h_le_hyp_9928 h_norm_hyp_30])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (convexMeasureDef_632 m (fun s => if s = 0 then e₀ else side) (coreArithmeticDef_2068 hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    CoreArithmeticNs2200.log_le_lem_246 (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.artin_galois_le_lem_1846
      (by linarith [h_log_hyp_70 b, hW, mul_nonneg h_le_hyp_9928 h_norm_hyp_30]) h_step_hyp_18722
  choose Q₀ h_ne_zero_hyp_604 hQq h_step_hyp_20778 h_le_hyp_1918 using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(h_ne_zero_hyp_604 b).ne'⟩
  have J₀ : ∀ b : Λ, w.ConvexMeasureNs1206 sc (Q₀ b) (convexMeasureDef_884 h η m f (coreArithmeticDef_2068 hrm (Sum.inr b))) := fun b =>
    ((hSup _ (h_step_hyp_2238 b)).1 (Q₀ b) ((le_max_right _ _).trans (h_step_hyp_20778 b)) ((h_le_hyp_1918 b).trans hUT)).some
  have hA' := ConvexMeasureNs1482.card_eq_of_log_zmod_lem (e := (coreArithmeticDef_2068 hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (h_step_hyp_20778 b), h_le_hyp_1918 b⟩) J₀ hA
  rw [← CoreArithmeticNs2200.zmod_le_lem_120] at hA'
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_55504 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun i => convexMeasureDef_884 h η m f (coreArithmeticDef_2068 hrm (Sum.inl i))) (CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X h_log_hyp_334 => (hd A X h_log_hyp_334).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left h_sqrt_hyp_22 hδ]
  have log_height_finrank_le_lem_62 : PolynomialRingsNs52.WittSubspaceNs42 (CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) S.y) (Θ ^ 2) ((logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := log_prop_lem_2 h_card_lt_hyp h_sqrt_hyp_10 h_prod_le_hyp_10 (convex_measure_prop_lem_496 (CoreArithmeticNs2200.convex_measure_prop_lem_436 (coreArithmeticDef_2068 hrm)) S.rat)
    refine witt_subspace_prop_lem_1006 hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := core_arithmetic_le_lem_2550 h_le_hyp_12366
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have h_step_hyp_47996 : PolynomialRingsNs52.MatrixLinearExpansionNs (CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) S.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (S.ζ (coreArithmeticDef_2068 hrm (Sum.inl a))).toConvexMeasureNs1988)
      ((2 * ε + ConvexMeasureNs1482.tendstoDef sc 5) * Real.sqrt (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ))) := by
    have hn := MatrixLinearExpansionNs.push (MatrixLinearExpansionNs.tensorLiouvilleDef_10 (CoreArithmeticNs2200.convex_measure_prop_lem_436 (coreArithmeticDef_2068 hrm)) S.sum_ne_zero_of_abs_lem)
    intro X hX
    calc dist ((CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) S.y).Y X)
          ((ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (S.ζ (coreArithmeticDef_2068 hrm (Sum.inl a))).toConvexMeasureNs1988).Y X)
        = dist ((CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) S.y).Y X)
          ((CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (S.ζ α).toConvexMeasureNs1988)).Y X) := by
          rw [CoreArithmeticNs2200.convex_measure_eq_of_zmod_lem_182 (coreArithmeticDef_2068 hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5) * Real.sqrt (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left h_step_hyp_34550 hε0
          have h2 := mul_nonneg h_sum_hyp_8 (Real.sqrt_nonneg (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) : ℝ))
          linarith
  let s' : AbelianHeightsNs16 w sc h η (fun a => convexMeasureDef_310 m f (coreArithmeticDef_2068 hrm (Sum.inl a)))
      (fun a => convexMeasureDef_632 m (fun s => if s = 0 then e₀ else side) (coreArithmeticDef_2068 hrm (Sum.inl a)))
      ((logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5) :=
    ⟨fun a => S.ζ (coreArithmeticDef_2068 hrm (Sum.inl a)), fun a => S.good (coreArithmeticDef_2068 hrm (Sum.inl a)),
      CoreArithmeticNs2200.IsZmodZmodPropPred18 (coreArithmeticDef_2068 hrm) S.y, log_height_finrank_le_lem_62, h_step_hyp_47996⟩
  have hP : (fun a : ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ => convexMeasureDef_310 m f (coreArithmeticDef_2068 hrm (Sum.inl a))) =
      fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_552 f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ =>
      convexMeasureDef_632 m (fun s => if s = 0 then e₀ else side) (coreArithmeticDef_2068 hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [convexMeasureDef_632, coreArithmeticDef_2068, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [convexMeasureDef_632, coreArithmeticDef_2068, h0]
  exact core_arithmetic_eq_lem_864 hP hq s' h_step_hyp_55504

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716
