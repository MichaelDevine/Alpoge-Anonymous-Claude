module
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.ConvexMeasureNs1006ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2182

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

theorem convex_measure_prop_lem_370 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q : ℕ} [NeZero MatrixLinearNs900] [NeZero Q],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q →
    ∀ (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (Φ := Φ) (β := β) (r := r) h η k₀ x).convex_measure_eq_lem_2594 h η))
      (val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
          ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) →
      ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 i)) Q
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (sc.G ^ 2) (2 * ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q _ _ hN hR hS J val_fld_1388 h_step_hyp_47996 i
  have hT := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hβ := hN.val_fld_5168
  have h_step_hyp_3454 := hN.prop_fld_1198
  have h_le_hyp_2242 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_le_hyp_7846 : 1200 * (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have hc : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have h_lt_hyp_184 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    unfold convexMeasureDef_276
    push_cast
    linarith
  have h_le_hyp_6660 : (convexMeasureDef_68 β r : ℝ) ≤ Θ := hR.val_fld_5334
  have prop_fld_1586 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h_le_hyp_14376 : 0 ≤ Θ := le_trans h_le_hyp_2242 h_le_hyp_6660
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.prop_fld_1010
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h_le_hyp_14376 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h_le_hyp_14376 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have h_le_hyp_13608 : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have det_eq_lem_132 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ h_lt_hyp_184
    have h_le_hyp_7764 : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [h_le_hyp_7764, det_eq_lem_132]
    have hss := mul_le_mul_of_nonneg_right h_le_hyp_13608 (le_trans (by norm_num) h_le_hyp_13608)
    linarith
  have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, some (primeDef_168 i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [primeDef_168]
  have hQ' : ∀ _α : ArtinGaloisNs1314 Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have h_mem_hyp_4282 : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.core_arithmetic_lt_lem_244.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     h_step_hyp_26376 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_mem_hyp_1032 : (Q : ℝ) ≤ MatrixLinearNs900 := by
    have a1 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left h_lt_hyp_742.le hk) hS.1
  have diff_on_diff_exists_lem_8 : ∀ _α : ArtinGaloisNs1314 Φ β r, Real.log MatrixLinearNs900 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log h_lt_hyp_742 h_mem_hyp_1032]
  have hnm : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have hE := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => MatrixLinearNs900) (Q' := fun _ => Q) hT
    (some (primeDef_168 i)) core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0) ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) hρ val_fld_1388 hQ' diff_on_diff_exists_lem_8 hnm
  have hn1 := CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0) h_step_hyp_47996
  have hn2 := PolynomialRingsNs52.MatrixLinearExpansionNs.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) hn1
  have h_sqrt_le_hyp_26 : Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul val_fld_2864] at h1
    calc Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left h_sqrt_le_hyp_26 (Real.rpow_nonneg val_fld_2864 _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_41612 : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 *
      Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) = ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [h_step_hyp_41612] at hd
  calc dist u ((convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
      ≤ dist u ((ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0)
          (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388))).Y X) +
        dist ((ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0)
          (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388))).Y X)
          ((convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X) :=
        dist_triangle _ _ _
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd h_sum_hyp_8)
    _ = 2 * ConvexMeasureNs1482.tendstoDef sc 5 := by ring

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2182
