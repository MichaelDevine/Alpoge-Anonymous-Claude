module
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130LogCardLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic1774
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic3282Part2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphNe
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic3264
public import Proofs.ConvexMeasure.CoreArithmeticNs800LogExp
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmeticNe
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs800LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic3282
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs580CombinatoricsGraph896
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs580

open Classical

set_option maxHeartbeats 800000 in
theorem core_arithmetic_le_lem_3218 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (MatrixLinearNs730 A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → ConvexMeasureNs1532.LogStruct46 ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → ConvexMeasureNs1968 η f → IsExpNeZeroPred6 cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    CoreArithmeticStruct56 C MatrixLinearNs730 A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 sc.T h sc.Y E ρ o ε U δ →
    IsConvexMeasurePropPred38 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : CoreArithmeticNs3078 w sc h η β ⌊cp * m / 2⌋₊ (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (coreArithmeticDef_340 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * logSumDef_2 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          MatrixLinearNs730 * h * Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (MatrixLinearNs730 * ⌊cp * m / 2⌋₊ * Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (MatrixLinearNs730 * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), ZmodLogZmodStruct w sc (2 ^ eq₂) ((coreArithmeticDef_340 f α).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs S.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((MatrixLinearNs730 * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨h_step_hyp_53090, hK⟩ := log_card_le_lem_288 hH
  obtain ⟨h_step_hyp_60790, hU⟩ := log_card_le_lem_110 hH hT
  obtain ⟨h_step_hyp_46334, hS⟩ := log_card_le_lem_54 hH
  obtain ⟨h_step_hyp_42884, hM⟩ := log_card_le_lem_82 hH
  refine ⟨max (max h_step_hyp_53090 h_step_hyp_60790) (max h_step_hyp_46334 h_step_hyp_42884), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, h_lt_hyp_1176, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, h_le_hyp_8496, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' MatrixLinearNs730 A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 w sc h E ρ o ε U δ
    hc' h_step_hyp_62178 hn hβ h_le_hyp_2972 h_step_hyp_43736 h_step_hyp_1012 hfm he₀ hE hε hδ ho hN h_step_hyp_41950
  subst hn
  have val_fld_5610 : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have val_fld_5594 : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.prop_fld_146
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := hN.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := hN.prop_fld_1688
  have h_lt_hyp_1032 : 0 < η := hN.val_fld_5752.coeff_eq_lem_930
  have h_le_hyp_6070 : η ≤ 1 / 10000 := hN.val_fld_5752.convex_measure_le_lem_2342
  have h_norm_hyp_30 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_card_hyp_30 : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_norm_hyp_30
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := Real.rpow_nonneg val_fld_2864 _
  have h_step_hyp_48016 : ConvexMeasureNs1532.LogStruct46 ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx1 hc' h_step_hyp_62178
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.prop_fld_190
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.witt_subspace_le_lem_90
  have hmn : m ≤ sc.n := hN.combinatorics_graph_le_lem_680
  have h_eq_hyp_7178 : IsExpNeZeroPred η m (fun α : ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ => coreArithmeticDef_914 f α) := core_arithmetic_eq_lem_24588 h_step_hyp_1012 hfm
  have h_iff_hyp_38 : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI h_ne_zero_hyp_120 : Nonempty (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), h_iff_hyp_38⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.val_fld_3970
  have h_nonempty_hyp_28 : Nonempty (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := h_ne_zero_hyp_120
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) h_step_hyp_44734 B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ h_step_hyp_48016 hx1 rfl
    (combinatorics_graph_prop_lem_896 hN.val_fld_5752 rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.polynomial_rings_eq_lem_4968 hrm hmn h_step_hyp_43736 hfm hN.convex_measure_le_lem_1188 hN.exp_le_lem_612 he₀ hN.log_le_fld hN.val_fld_4748 hN.prop_fld_128 hE hN.absSumDef_8 hN.tot_deg_le_fld hε hN.card_le_lem_534
    ho hN.core_arithmetic_le_lem_2186 hδ hN.combinatorics_graph_le_lem_2790 hN.core_arithmetic_le_lem_1444 h_step_hyp_41950
  have h_card_hyp_150 : Fintype.card ((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, card_eq_lem_160 m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have h_step_hyp_17890 : (Fintype.card ((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [h_card_hyp_150]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have h_step_hyp_1956 := card_sum_le_lem_6 (fun α : (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1.1))
    (fun α j k => convex_measure_le_lem_952 _ j k) h_lt_hyp_1032 h_le_hyp_6070 m
  have h_sum_le_hyp_56 : 0 ≤ ∑ α : (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1.1)) η m 0 (logDef_38 η) :=
    Finset.sum_nonneg fun α _ => prime_spectrum_log_le_lem_2 _ h_lt_hyp_1032.le _ _ _
  have h_exp_card_le_hyp_4 : (1 : ℝ) ≤ h_step_hyp_44734 := by linarith [hN.val_fld_5752.ge]
  have h_le_hyp_9864 : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ h_exp_card_le_hyp_4) hN.convex_measure_le_lem_1188
  have h_eq_hyp_986 : IsExpNeZeroPred η m (fun α : (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => coreArithmeticDef_914 f α.1.1) := by
    unfold IsExpNeZeroPred at h_eq_hyp_7178 ⊢
    exact ⟨fun α k => h_eq_hyp_7178.1 α.1.1 k, fun α k => h_eq_hyp_7178.2 α.1.1 k⟩
  have h_log_hyp_190 : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) h_step_hyp_59700 B x w sc h η m ⌊cp * m / 2⌋₊ (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => coreArithmeticDef_914 f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    h_step_hyp_48016 hx1 (combinatorics_graph_prop_lem_896 hN.val_fld_322 rfl le_rfl h_card_hyp_150.le) hN.clog hN.prop_fld_1812 hr1 hrm.le (by exact_mod_cast hmn)
    h_eq_hyp_986 h_nonempty_hyp_28 (Real.rpow_pos_of_pos (by linarith) _) hN.val_fld_4594 hN.val_fld_752 hN.prop_fld_498
    hN.side_eq hN.val_fld_2036 hN.log_le_fld_58 hN.val_fld_2946 hN.val_fld_956 hN.val_fld_1058 hN.val_fld_192
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_exp_card_le_hyp_4 val_fld_5594) h_le_hyp_9864) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_le_hyp_56) h_log_hyp_190)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_hyp_1956 (by linarith : (0 : ℝ) ≤ h)) h_log_hyp_190
      have h2 := hN.D₁
      rw [h_step_hyp_17890] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold sqrtDef_8; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg val_fld_2864 _))
    hN.prop_fld_2300 (add_nonneg (mul_nonneg val_fld_5594 hε) h_sum_hyp_8) hN.prop_fld_580 (add_nonneg (mul_nonneg val_fld_5594 hδ) h_sum_hyp_8) hN.val_fld_4330
    (by linarith [hN.core_arithmetic_le_lem_1444]) S₁
  have h_le_hyp_2376 : 0 ≤ sqrtDef_8 N₀ κ sc.T o := by
    unfold sqrtDef_8; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg val_fld_2864 _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at h_le_hyp_9864; linarith
  have h_step_hyp_22660 : Nonempty ((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := h_nonempty_hyp_28
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have h_le_hyp_11074 : (0 : ℝ) ≤ h_step_hyp_59700 := by linarith [hN.val_fld_322.ge]
  have h_card_hyp_22 : Fintype.card (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, h_card_hyp_150, Fintype.card_fin]
  have h_step_hyp_8424 : (Fintype.card (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_card_hyp_22]; push_cast; ring
  have h_sum_hyp_110 := card_sum_le_lem_6 (fun α : ((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => IsCoreArithmeticLtPred40 ⌊cp * m / 2⌋₊ (coreArithmeticDef_914 f α.1.1.1) α.2)
    (fun α j k => (log_prop_lem_26 hr1 (h_eq_hyp_7178.1 α.1.1.1) (core_arithmetic_ne_zero_lem_262 h_lt_hyp_1032 h_eq_hyp_7178 α.1.1.1) α.2).2.1 j k) h_lt_hyp_1032 h_le_hyp_6070 m
  have h_sum_le_hyp_22 : 0 ≤ ∑ α : ((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      AbelianHeightsNs136.wt (IsCoreArithmeticLtPred40 ⌊cp * m / 2⌋₊ (coreArithmeticDef_914 f α.1.1.1) α.2) η m 0 (logDef_38 η) :=
    Finset.sum_nonneg fun α _ => prime_spectrum_log_le_lem_2 _ h_lt_hyp_1032.le _ _ _
  have h_le_hyp_13642 : 0 ≤ AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold AlgClosureLoc4; exact mul_nonneg val_fld_5594 (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170
  have h_le_hyp_2696 : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg val_fld_5594 (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) h_step_hyp_10988 B x w sc h η m ⌊cp * m / 2⌋₊ ((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => coreArithmeticDef_914 f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    h_step_hyp_48016 hx1 (combinatorics_graph_prop_lem_896 hN.val_fld_2794 rfl le_rfl h_card_hyp_22.le) hN.clog hN.log_le_fld_72 hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) h_eq_hyp_986 h_step_hyp_22660 hN.prop_fld_1722 hN.exp_fld_4 hN.val_fld_5914 hN.N'_le
    hN.val_fld_1290 hN.val_fld_5370 hN.val_fld_5658 hN.val_fld_2294 hN.val_fld_2526 hN.val_fld_1616 hN.prop_fld_816 hN.log_le_fld_38 hN.prop_fld_1180
    (Real.one_le_rpow (by linarith [hN.val_fld_322.ge]) val_fld_5594) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_le_hyp_22) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg val_fld_5594 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sum_hyp_110 (by linarith : (0 : ℝ) ≤ h)) heq
      rw [h_step_hyp_8424] at h1 ⊢
      unfold AlgClosureLoc4
      linarith)
    h_le_hyp_13642 (le_of_eq (by unfold AlgClosureLoc4; ring))
    (add_nonneg (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376) (Real.rpow_nonneg val_fld_2864 _)) hN.prop_fld_960
    (add_nonneg (add_nonneg (mul_nonneg val_fld_5594 (add_nonneg (mul_nonneg val_fld_5594 hε) h_sum_hyp_8))
      (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376)) (Real.rpow_nonneg h_le_hyp_11074 _)) hN.tot_deg_le_of_mvpoly_poly_lem_220 hN.val_fld_6116
    (add_nonneg (add_nonneg (mul_nonneg val_fld_5594 (add_nonneg (mul_nonneg val_fld_5594 hδ) h_sum_hyp_8))
      (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376)) (Real.rpow_nonneg h_le_hyp_11074 _))
    (by linarith [hN.val_fld_1036]) (by linarith [hN.core_arithmetic_le_lem_1444])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376)) h_sum_hyp_8)
    (div_nonneg val_fld_5594 val_fld_2864) (by norm_num) (by linarith [hN.val_fld_2384]) S₂
  have h_le_hyp_3336 : (1 : ℝ) ≤ h_step_hyp_10988 := by linarith [hN.val_fld_2794.ge]
  have h_le_hyp_7014 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_le_hyp_3336 (by positivity)) hN.val_fld_5914
  have h_step_hyp_43518 : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at h_le_hyp_7014; linarith
  have h_nonempty_hyp_26 : Nonempty (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := h_step_hyp_22660
    exact ⟨(g, ⟨0, h_step_hyp_43518⟩)⟩
  have h_card_hyp_28 : Fintype.card ((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_card_hyp_150, Fintype.card_fin, Fintype.card_fin]
  have h_step_hyp_42050 : (Fintype.card ((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_card_hyp_28]; push_cast; ring
  have h_eq_hyp_2060 := card_sum_le_lem_6 (fun α : (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 ⌊cp * m / 2⌋₊ (coreArithmeticDef_914 f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((log_prop_lem_26 hr1 (h_eq_hyp_7178.1 α.1.1.1.1) (core_arithmetic_ne_zero_lem_262 h_lt_hyp_1032 h_eq_hyp_7178 α.1.1.1.1) α.2).2.1 j k)) h_lt_hyp_1032 h_le_hyp_6070 m
  have h_sum_le_hyp_124 : 0 ≤ ∑ α : (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 ⌊cp * m / 2⌋₊ (coreArithmeticDef_914 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (logDef_38 η) :=
    Finset.sum_nonneg fun α _ => prime_spectrum_log_le_lem_2 _ h_lt_hyp_1032.le _ _ _
  have h_step_hyp_58154 : 0 ≤ AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold AlgClosureLoc4 at h_le_hyp_13642 ⊢; exact mul_nonneg val_fld_5594 (add_nonneg h_le_hyp_13642 (by positivity))
  have h_le_hyp_8660 : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170
  have h_step_hyp_34250 : IsExpNeZeroPred η m (fun α : (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => coreArithmeticDef_914 f α.1.1.1) := by
    unfold IsExpNeZeroPred at h_eq_hyp_7178 ⊢
    exact ⟨fun α k => h_eq_hyp_7178.1 α.1.1.1 k, fun α k => h_eq_hyp_7178.2 α.1.1.1 k⟩
  have val_fld_3162 : h * (∑ α : (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 ⌊cp * m / 2⌋₊ (coreArithmeticDef_914 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (logDef_38 η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_eq_hyp_2060 (by linarith : (0 : ℝ) ≤ h)) h_le_hyp_8660
    rw [h_step_hyp_42050] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [AlgClosureLoc4]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, h_step_hyp_47996⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) h_step_hyp_47818 B x w sc h η β m ⌊cp * m / 2⌋₊
    (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => coreArithmeticDef_914 f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (AlgClosureLoc4 (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    h_step_hyp_48016 hx1 (combinatorics_graph_prop_lem_896 hN.val_fld_6738 rfl le_rfl h_card_hyp_28.le) hN.clog hβ h_le_hyp_2972 hr1 hrm.le (by exact_mod_cast hmn)
    h_step_hyp_34250 (fun α k hk => core_arithmetic_le_lem_4196 hcp h_lt_hyp_1032 h_le_hyp_6070 hβ h_le_hyp_2972 h_step_hyp_1012 α.1.1.1 k hk) h_nonempty_hyp_26 hN.prop_fld_1722 hN.exp_fld_6
    hN.val_fld_520 hN.val_fld_6376 hN.log_le_fld_2
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_le_hyp_3336 val_fld_5594) h_le_hyp_7014) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_le_hyp_124) h_le_hyp_8660)
      (mul_nonneg (mul_nonneg (mul_nonneg val_fld_5594 (by linarith)) (Nat.cast_nonneg _)) (add_nonneg h_le_hyp_13642 (by positivity))))
    (le_trans val_fld_3162 hN.D₃) h_step_hyp_58154 (le_of_eq (by unfold AlgClosureLoc4; ring))
    hN.val_fld_5738 hN.val_fld_3752
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [val_fld_3162]) (by norm_num))
      (Nat.cast_nonneg _)) hN.val_fld_1414)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376) (Real.rpow_nonneg val_fld_2864 _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864 _))))
    hN.prop_fld_2030 (mul_nonneg val_fld_5594 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg val_fld_5594 (add_nonneg (mul_nonneg val_fld_5594 hε) h_sum_hyp_8)) (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376)) (Real.rpow_nonneg h_le_hyp_11074 _)) h_sum_hyp_8)) hN.prop_fld_2330 (mul_nonneg val_fld_5594 (add_nonneg (add_nonneg (add_nonneg (mul_nonneg val_fld_5594 (add_nonneg (mul_nonneg val_fld_5594 hδ) h_sum_hyp_8)) (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376)) (Real.rpow_nonneg h_le_hyp_11074 _)) h_sum_hyp_8))
    (by linarith [hN.log_le_fld_10]) (by linarith [hN.core_arithmetic_le_lem_1444])
    (mul_nonneg val_fld_5594 (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg val_fld_5594 (by positivity)) h_le_hyp_2376)) h_sum_hyp_8) (div_nonneg val_fld_5594 val_fld_2864)) h_sum_hyp_8))
    (mul_nonneg (mul_nonneg val_fld_5594 (Nat.cast_nonneg _)) (div_nonneg val_fld_5594 val_fld_2864))
    (mul_nonneg (mul_nonneg val_fld_5594 (Nat.cast_nonneg _)) (by positivity)) hN.val_fld_314 S₃
  let IsArtinGaloisLtPred82 : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) IsArtinGaloisLtPred82).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let coreArithmeticDef_660 : CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have h_card_le_hyp_80 : (Fintype.card (((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr coreArithmeticDef_660]
  have h_sum_hyp_58 : (∑ α : ((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 ⌊cp * m / 2⌋₊ (coreArithmeticDef_914 f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      logSumDef_2 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold logSumDef_2
    exact (Fintype.sum_equiv coreArithmeticDef_660 _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := core_arithmetic_eq_lem_14714 e' S₄
  obtain ⟨I'', h_step_hyp_60338⟩ := core_arithmetic_prop_lem_3264 I'
    (D' := h * logSumDef_2 η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      MatrixLinearNs730 * h * Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (MatrixLinearNs730 * ⌊cp * m / 2⌋₊ * Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [h_sum_hyp_58, h_card_le_hyp_80]
      have := mul_le_mul_of_nonneg_left hN.val_fld_1792
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [h_card_le_hyp_80, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.sqrt_fld (Real.sqrt_nonneg (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.val_fld_640
    (by
      rw [h_card_le_hyp_80, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq val_fld_5594]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.val_fld_6402 hc0
      linarith)
    (by linarith [hN.log_le_fld_4]) hN.prop_fld_2014 hN.val_fld_1534 hN.val_fld_5712 hN.val_fld_3626
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [h_step_hyp_60338]
  have h_le_hyp_8176 := hI' ζ _ h_step_hyp_47996
  refine fun X hX => (h_le_hyp_8176 X hX).trans ?_
  rw [h_card_le_hyp_80]
  exact mul_le_mul_of_nonneg_right hN.prop_fld_1572 (Real.sqrt_nonneg _)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
