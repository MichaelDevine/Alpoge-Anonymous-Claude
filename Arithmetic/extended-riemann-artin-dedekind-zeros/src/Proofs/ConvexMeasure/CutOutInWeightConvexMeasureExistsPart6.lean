module
public import Proofs.ConvexMeasure.ConvexMeasureNs1030ConvexMeasure270
public import Proofs.ConvexMeasure.ConvexMeasureNs1736AbsLe6
public import Proofs.ConvexMeasure.ConvexMeasureNs2112CoreArithmetic60
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred18 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)) →
    (∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) → (∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) →
    (∀ α j k, CoreArithmeticNs130.IsExpLtPred6 η β k → h_step_hyp_58240 α j k = CoreArithmeticNs130.artinGaloisDef_26 r α.2 j k) →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_step_hyp_43606 ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.ConvexMeasureNs1206 sc Q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η),
      ∀ J' : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q' ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η),
        MatrixLinearExpansionNs (convexMeasureDef_618 h Q' R₀ (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J' x).toArtinGaloisNs814.toConvexMeasureNs1988) ((C * ConvexMeasureNs1482.tendstoDef sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) + C * ConvexMeasureNs1482.tendstoDef sc 7 + C / (convexMeasureDef_756 h * convexMeasureDef_276 β r))

namespace ConvexMeasureNs1252

theorem convex_measure_eq_lem_3854 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem convex_measure_prop_lem_1220 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ}
    (h : MatrixLinearExpansionNs y (ConvexMeasureNs1988.smul 1 y') e) : MatrixLinearExpansionNs y y' e := fun X hX => by
  have h1 : (ConvexMeasureNs1988.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem convex_measure_le_lem_478 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) mvpoly_poly_supp_mem_lem_114.1
  have h_le_hyp_11280 : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ mvpoly_poly_supp_mem_lem_114.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold ConvexMeasureNs1482.tendstoDef
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) h_le_hyp_11280

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_zero_lem_392 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)) →
    (∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) → (∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) →
    (∀ α j k, CoreArithmeticNs130.IsExpLtPred6 η β k → h_step_hyp_58240 α j k = CoreArithmeticNs130.artinGaloisDef_26 r α.2 j k) →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_step_hyp_43606 ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.ConvexMeasureNs1206 sc Q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η),
      ∀ J' : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q' ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η),
        MatrixLinearExpansionNs (convexMeasureDef_618 h Q' R₀ (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J' x).toArtinGaloisNs814.toConvexMeasureNs1988) ((C * ConvexMeasureNs1482.tendstoDef sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) +
            C * ConvexMeasureNs1482.tendstoDef sc 7 + C / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) := by
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs1030.convex_measure_eq_zero_lem_672
  obtain ⟨artinGaloisDef_92, CoreArithmeticNs2008, hB⟩ := ConvexMeasureNs1736.abs_le_lem_6
  obtain ⟨cS, hS⟩ := ConvexMeasureNs2112.coreArithmeticDef_60
  refine ⟨max coreArithmeticDef_2748 (max artinGaloisDef_92 cS), max CoreArithmeticNs2008 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_58240 Q Q' _ _ R₀ hN hR hst hle h_step_hyp_50300 h_step_hyp_59502 h_step_hyp_2524 h_step_hyp_15308 h_le_hyp_12914 h_le_hyp_1918
    hq₀ h_log_le_hyp_462 hR₀ h_step_hyp_34664 J J'
  have hRA := hR.mono (le_max_left coreArithmeticDef_2748 (max artinGaloisDef_92 cS))
  have h_le_hyp_8554 := hR.mono ((le_max_left artinGaloisDef_92 cS).trans (le_max_right coreArithmeticDef_2748 (max artinGaloisDef_92 cS)))
  have hRS := hR.mono ((le_max_right artinGaloisDef_92 cS).trans (le_max_right coreArithmeticDef_2748 (max artinGaloisDef_92 cS)))
  obtain ⟨h_le_hyp_5804, h_tendsto_hyp_58, h_le_hyp_7066, h_le_hyp_8320, h_card_hyp_30, h_le_hyp_2036, h2t, h_le_hyp_5278⟩ := hS hN hRS.env hRS.val_fld_5334 hRS.prop_fld_358
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hA hN hRA hst hle h_step_hyp_50300 h_le_hyp_12914 h_le_hyp_1918 J
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) mvpoly_poly_supp_mem_lem_114.1
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_hyp_1918.trans hR.prop_fld_1702
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have h_lt_hyp_2238 : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have h_le_hyp_4438 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ h_step_hyp_2524
    have h4 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have hr1 : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (convexMeasureDef_68 β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_ne_zero_hyp_2010 zero_le_one (by linarith)
      linarith
    nlinarith
  have h_log_eq_hyp_6 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_lt_hyp_2238 h_le_hyp_4438
    linarith
  have hnm : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.prop_fld_500
  have matrix_linear_exists_lem_1318 : 0 < Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) := NNReal.coe_pos.mp (val_fld_2864.trans_le h_tendsto_hyp_58)
  have h_lt_hyp_894 : (0 : ℝ) < convexMeasureDef_276 β r := Nat.cast_pos.mpr (by have := hN.prop_fld_2116; unfold convexMeasureDef_276; omega)
  have h_step_hyp_53030 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := mul_nonneg (by unfold convexMeasureDef_756; linarith [hN.h_pos]) h_lt_hyp_894.le
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred primeDef_168 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [primeDef_168]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (primeDef_168 i) : Node2) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [primeDef_168] <;> norm_num
  have h_step_hyp_4362 : ∀ i : Fin 3, MatrixLinearExpansionNs (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q'
      (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q') (some (primeDef_168 i)) (2 * r : ℝ≥0)
        (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)))
      ((((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 *
        Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))) :=
    fun i => PolynomialRingsNs52.MatrixLinearExpansionNs.smul _ (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (q' := fun _ => Q')
      (some (primeDef_168 i)) (2 * r : ℝ≥0) h_step_hyp_40812)
  have h_mem_hyp_2336 := PolynomialRingsNs52.MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_68 matrix_linear_exists_lem_288 (by norm_num : 0 < 3) matrix_linear_exists_lem_1318 R₀ h_step_hyp_4362
  have h_le_hyp_13352 : ∀ (_ : Fin 3) (_ : ArtinGaloisNs1314 Φ β r),
      (3 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ h_step_hyp_2524
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [complex_analytic_lt_lem_12, hp]
  have h_eq_hyp_2992 : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr matrix_linear_exists_lem_1318), Real.coe_toNNReal _ h_step_hyp_53030]
    linarith
  have val_fld_3886 := CoreArithmeticNs32.convex_measure_prop_of_inj_abs_lem_2 (k := 3) mvpoly_poly_supp_mem_lem_114 inj_eq_lem_68 le_rfl (by push_cast; linarith) matrix_linear_exists_lem_288
    ⟨fun i => by fin_cases i <;> simp [primeDef_168] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r)) h_tendsto_hyp_58 h_le_hyp_7066 R₀ h_step_hyp_34664 h_le_hyp_8320 (fun i => some (primeDef_168 i)) hnd
    (fun _ => (convexMeasureDef_276 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_card_hyp_30) (g := fun _ => ConvexMeasureNs1030.IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240)
    (fun _ x => (val_fld_1388 x).convex_measure_eq_lem_2594) (fun _ x => (val_fld_1388 x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => h_log_hyp_64)
    (fun _ => val_fld_1388) Q' h_le_hyp_13352 hq₀ (o := ConvexMeasureNs1482.tendstoDef sc 5) (convex_measure_le_lem_478 mvpoly_poly_supp_mem_lem_114)
    (fun i => ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 (some (primeDef_168 i)) (hnd i) (2 * r : ℝ≥0)
      ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) h_card_hyp_30 val_fld_1388 (fun _ => hq₀) (fun _ => h_log_eq_hyp_6) hnm) h_eq_hyp_2992)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η)
    (fun x => (J' x).convex_measure_eq_lem_2594) (fun x => (J' x).le_one) J' _ (hB hN h_le_hyp_8554 hst hle h_step_hyp_50300)
  have hfin := convex_measure_eq_lem_3854 h_mem_hyp_2336 (convex_measure_prop_lem_1220 val_fld_3886)
  intro X hX
  refine (hfin X hX).trans ?_
  have h_le_hyp_5530 : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (convexMeasureDef_276 β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ h_lt_hyp_894.ne'
  have prop_fld_1538 : (0 : ℝ) ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg _)
  have hCB : CoreArithmeticNs2008 ≤ max CoreArithmeticNs2008 0 := le_max_left _ _
  have h_eq_hyp_7472 : 0 ≤ max CoreArithmeticNs2008 0 := le_max_right _ _
  have a0 : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 *
      Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) = ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, h_le_hyp_5530, one_mul]
  have a1 := mul_le_mul_of_nonneg_right h_le_hyp_2036 prop_fld_1538
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg h_le_hyp_5278 prop_fld_1538)
  have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs prop_fld_1538)
  have polynomial_rings_le_lem_1056 := mul_nonneg hs prop_fld_1538
  have polynomial_rings_exists_lem_148 := mul_nonneg h_eq_hyp_7472 (mul_nonneg h_le_hyp_5278 prop_fld_1538)
  have a7 : 0 ≤ (max CoreArithmeticNs2008 0 + 100) / (convexMeasureDef_756 h * convexMeasureDef_276 β r) := div_nonneg (by linarith) h_step_hyp_53030
  have a2 := mul_nonneg h_le_hyp_5278 prop_fld_1538
  have h_eq_hyp_5934 := mul_nonneg h_eq_hyp_7472 (mul_nonneg hs prop_fld_1538)
  have h_le_hyp_13872 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have core_arithmetic_le_lem_6554 := mul_nonneg h_eq_hyp_7472 (h_le_hyp_5278.trans h_le_hyp_13872)
  rw [a0]
  linarith [a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, h_eq_hyp_5934, a7, core_arithmetic_le_lem_6554, h2t, h_le_hyp_13872, h_le_hyp_5278]

end ConvexMeasureNs1252

theorem convex_measure_eq_lem_2466 : IsConvexMeasureExistsPred18 := by
  obtain ⟨c, C, hC⟩ := ConvexMeasureNs1252.convex_measure_eq_zero_lem_392
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_58240 Q Q' _ _ R₀ hN hR hst hle h_step_hyp_50300 h_le_hyp_860 h_step_hyp_2524 h_step_hyp_5246 h_le_hyp_12914 h_le_hyp_1918
    hq₀ h_log_le_hyp_462 hR₀ h_step_hyp_34664 J J' X hX
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.polynomial_rings_exists_lem_300.1
  have h_le_hyp_13872 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (by linarith) _
  have h_step_hyp_53030 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := mul_nonneg (by unfold convexMeasureDef_756; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle h_step_hyp_50300 h_le_hyp_860 h_step_hyp_2524 ((Real.rpow_le_rpow_of_exponent_le val_fld_5822 (le_max_left _ _)).trans h_step_hyp_5246) h_le_hyp_12914 h_le_hyp_1918 hq₀ h_log_le_hyp_462 hR₀ h_step_hyp_34664 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg _)
  have prop_fld_2190 : C ≤ max C 0 := le_max_left _ _
  have h_le_hyp_8794 : 0 ≤ max C 0 := le_max_right _ _
  have mvpoly_poly_eq_lem_1986 : C * ConvexMeasureNs1482.tendstoDef sc 5 ≤ max C 0 * ConvexMeasureNs1482.tendstoDef sc 7 :=
    (mul_le_mul_of_nonneg_right prop_fld_2190 h_le_hyp_5278).trans (mul_le_mul_of_nonneg_left h_le_hyp_13872 h_le_hyp_8794)
  have polynomial_rings_eq_lem_4406 : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right prop_fld_2190 hs
  have polynomial_rings_eq_lem_3516 : C / (convexMeasureDef_756 h * convexMeasureDef_276 β r) ≤ max C 0 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) := div_le_div_of_nonneg_right prop_fld_2190 h_step_hyp_53030
  have polynomial_rings_exists_lem_690 : 0 ≤ max C 0 * ConvexMeasureNs1482.tendstoDef sc 7 := mul_nonneg h_le_hyp_8794 (h_le_hyp_5278.trans h_le_hyp_13872)
  have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_right (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) hM
  have val_fld_2500 : C * ConvexMeasureNs1482.tendstoDef sc 7 ≤ max C 0 * ConvexMeasureNs1482.tendstoDef sc 7 := mul_le_mul_of_nonneg_right prop_fld_2190 (h_le_hyp_5278.trans h_le_hyp_13872)
  linarith

end ArtinDedekindLSeries.CutOutInWeight
