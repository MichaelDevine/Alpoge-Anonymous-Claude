module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs102CombinatoricsGraphLePart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs102CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs102CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs102CoreArithmeticLePart2
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ZmodEq264

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem combinatorics_graph_le_lem_1118 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : MatrixLinearNs1586 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      WittSubspaceNs42 y R' D o → TensorLiouvilleNs16 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ α)) →
        Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) e₁) →
      ∃ I : CoreArithmeticNs3078 (w := w) sc h η β m (Fin κ) q q₁ (fun α => coreArithmeticDef_2620 η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + tendstoDef sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + tendstoDef sc 2)
          ((e₁ + e + tendstoDef sc 9) / Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = core_arithmetic_prop_of_inj_lem 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := CoreArithmeticNs102.combinatorics_graph_le_lem_1244 hH
  obtain ⟨a₂, hA₂⟩ := CoreArithmeticNs102.combinatorics_graph_le_lem_2444 hH
  obtain ⟨a₃, h_exists_hyp_70⟩ := CoreArithmeticNs102.core_arithmetic_le_lem_6326 hH
  obtain ⟨a₄, h_step_hyp_28442⟩ := CoreArithmeticNs102.core_arithmetic_le_lem_6008 hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := h_exists_hyp_70 ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := h_step_hyp_28442 ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS β hβ W q q₁ _ _ _ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ e₁ Λ e hR' hD0 h_eq_hyp_6942
    ho h_step_hyp_62336 hδ he₁ he hΛ h_le_hyp_9626 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W q q₁ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_eq_hyp_6942 ho h_step_hyp_62336 hδ he₁ he hΛ h_le_hyp_9626 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W q q₁ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_eq_hyp_6942 ho h_step_hyp_62336 hδ he₁ he hΛ h_le_hyp_9626 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W q q₁ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_eq_hyp_6942 ho h_step_hyp_62336 hδ he₁ he hΛ h_le_hyp_9626 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W q q₁ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_eq_hyp_6942 ho h_step_hyp_62336 hδ he₁ he hΛ h_le_hyp_9626 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42
  have hκ : 0 < κ := by
    rw [hS.prop_fld_498]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_log_le_hyp_632 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.prop_fld_1952
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg h_le_hyp_6660 _) hc (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 : Real.log (∏ _α : MatrixLinearNs1586 κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
    have h_le_hyp_6188 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.prop_fld_2256]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_hyp_6660 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.exp_le_lem_612 h_log_le_hyp_632 (mul_nonneg h_le_hyp_6660 (by linarith))
          exact mul_le_mul h_le_hyp_4042 h_le_hyp_6188 (by positivity) h_le_hyp_6660
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.core_arithmetic_le_lem_686]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have h_step_hyp_48954 : TensorLiouvilleNs16 (core_arithmetic_prop_of_inj_lem 1 (fun _ : MatrixLinearNs1586 κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := convex_measure_prop_of_log_prod_lem_10 (q' := fun _ : MatrixLinearNs1586 κ m => q) 1 y mvpoly_poly_tot_deg_le_lem_206
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    prop_fld_1368 := fun α j k => core_arithmetic_le_lem_4042 hS.m_pos α.2 j k
    prop_fld_376 := fun α j k => core_arithmetic_le_lem_1008 hS.hη (-(kl : ℤ)) m α.2 j k
    prop_fld_1660 := fun α j k hk => core_arithmetic_eq_zero_lem_414 hk m α.2 j
    prop_fld_1416 := fun α j k hk => core_arithmetic_eq_lem_12038 (core_arithmetic_prop_lem_3920 hS.hη hS.val_fld_128 hβ hk) m α.2 j
    y := core_arithmetic_prop_of_inj_lem 1 (fun _ : MatrixLinearNs1586 κ m => q) y
    rat := P₁
    abs_le_lem_2132 := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := h_step_hyp_48954
    val_fld_4388 := h_le_hyp_2766 }, rfl⟩

end ArtinDedekindLSeries.Base
