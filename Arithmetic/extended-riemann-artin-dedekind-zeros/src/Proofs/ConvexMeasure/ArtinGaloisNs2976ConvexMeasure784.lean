module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1078LogLe138
public import Proofs.ConvexMeasure.ConvexMeasureNs1810MeasurableLe38
public import Proofs.MatrixLinear.ConvexMeasureNs176FrameMatrixDetLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ArtinGaloisNs2976

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

private theorem convex_measure_prop_lem_784 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem convex_measure_le_lem_4106 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem convex_measure_le_lem_686 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem convex_measure_le_lem_166 {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem convex_measure_le_lem_378 {sc : CoreArithmeticNs3364} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 / 10 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_hyp_48100
  rw [ConvexMeasureNs1482.tendstoDef, Real.rpow_neg val_fld_2864.le]
  linarith

def IsConvexMeasureExistsPred88 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q h_step_hyp_55798 Q₂ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero h_step_hyp_55798] [NeZero Q₂],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q₂ ≤ h_step_hyp_55798 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → h_step_hyp_43606 ≤ Real.log h_step_hyp_55798 → Real.log h_step_hyp_55798 ≤ US →
    ∀ (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc h_step_hyp_55798 (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (B : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q),
      MatrixLinearNs1134 (fun o => (B₂ o, B o)) →
      dist ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0)
              (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
              (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) J)).Y B)
        ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0)
              (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0)
              (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) J₂)).Y (fun o => IsZmodZmodEqPred20 (B₂ o) (B o))) ≤ C * ConvexMeasureNs1482.tendstoDef sc 5

theorem convex_measure_eq_lem_1808 : IsConvexMeasureExistsPred88 := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q h_step_hyp_55798 Q₂ _ _ _ _ hN hR h_le_hyp_8790 h_step_hyp_27704 h_step_hyp_34450 h_step_hyp_2524 hlo mvpoly_poly_ideal_exists_lem_42 h_lt_hyp_1814 h_log_hyp_138
    J J₂ v B₂ B hB
  have hT := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5458
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_1842 := convex_measure_le_lem_4106 val_fld_5458
  have hε := convex_measure_le_lem_378 val_fld_5458
  clear val_fld_5458
  have hss := convex_measure_le_lem_166 val_fld_2864.le
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.val_fld_5334
  have h_step_hyp_55768 : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := convex_measure_le_lem_686 h_le_hyp_6660 hR.env.prop_fld_1010
  have h_eq_hyp_2206 : (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h_le_hyp_4054 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.val_fld_5168]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.prop_fld_1198]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact h_le_hyp_4054.trans (Nat.le_ceil _)
  have hr1 : (convexMeasureDef_68 β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.val_fld_5334.trans h_step_hyp_55768
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right h_le_hyp_1842 (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + convexMeasureDef_68 β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.prop_fld_500
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := le_trans val_fld_5822 sc.polynomial_rings_le_lem_1844
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hR.env.prop_fld_1654
  have hh : 0 < h := hN.h_pos
  have h_le_hyp_8702 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_le_hyp_5100 : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.prop_fld_1580 hh.le
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hR.env.polynomial_rings_le_lem_1844
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_le_hyp_692 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have h_le_hyp_12978 : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (one_le_pow₀ val_fld_5822))) h_step_hyp_2524
  have h_mem_hyp_746 : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) val_fld_5822
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) h_le_hyp_5100
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff val_fld_2864.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left h_step_hyp_2524 (by positivity)
  have h_eq_hyp_4784 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have h_mem_hyp_4282 : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ val_fld_5822 (by norm_num : 2 ≠ 0)) ha).trans h_step_hyp_34450
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, val_fld_2864.le⟩)).trans h_mem_hyp_4282
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    exact h_eq_hyp_4784
  have h_le_hyp_13186 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := h_eq_hyp_4784.trans (mul_le_mul_of_nonneg_left h_le_hyp_12978 h_le_hyp_8702.le)
  have h_step_hyp_25724 : Real.log MatrixLinearNs900 ≤ sc.T ^ ((1 : ℝ) / 1000) := mvpoly_poly_ideal_exists_lem_42.trans hR.prop_fld_1702
  have h_log_le_hyp_348 : Real.log h_step_hyp_55798 ≤ sc.T ^ ((1 : ℝ) / 1000) := h_log_hyp_138.trans hR.prop_fld_1702
  have hfac : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)])) (one_le_pow₀ val_fld_5822)
  have h_le_hyp_7830 : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) h_le_hyp_8790)).trans h_step_hyp_25724
  have h_log_le_hyp_948 : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) h_step_hyp_27704)).trans h_log_le_hyp_348
  have complex_analytic_lt_lem_12 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (convexMeasureDef_68 β r)
  have h3 : 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ MatrixLinearNs900 := by
    have hp : (0 : ℝ) ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ convexMeasureDef_68 β r * (((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ convexMeasureDef_68 β r * (((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right complex_analytic_lt_lem_12 hp
      _ = 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ MatrixLinearNs900 := h_le_hyp_8790
  have h_step_hyp_59318 : 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ h_step_hyp_55798 := by
    have hp : (0 : ℝ) ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ convexMeasureDef_68 β r * (((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ convexMeasureDef_68 β r * (((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right complex_analytic_lt_lem_12 hp
      _ = 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ h_step_hyp_55798 := h_step_hyp_27704
  have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, some (primeDef_168 v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = primeDef_168 v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [primeDef_168]
  have hst : ∀ α : ArtinGaloisNs1314 Φ β r, AnalyticZeroFree.ConvexMeasureNs1910 sc.n (ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => ConvexMeasureNs1810.convex_measure_prop_lem_1440 hN hR.r_le _ _
  have hg : ∀ (α : ArtinGaloisNs1314 Φ β r) (m : ℕ) (μ : ℝ), ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => ConvexMeasureNs1810.convex_measure_le_lem_2526 hN _ _ m μ
  have h_step_hyp_8448 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_58 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => h_step_hyp_55798)
    (Q' := fun _ => Q₂) (g := fun α : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (primeDef_168 v)) core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => h_step_hyp_59318) (fun _ => h_le_hyp_13186) (fun _ => h_log_le_hyp_348) hM
  have hyS := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_58 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => MatrixLinearNs900)
    (Q' := fun _ => Q) (g := fun α : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (primeDef_168 v)) core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => h_eq_hyp_4784) (fun _ => h_step_hyp_25724) hM
  have h_eq_hyp_3016 := CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => h_step_hyp_55798)
    (Q' := fun _ => Q₂) (g := fun α : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (primeDef_168 v)) core_arithmetic_eq_lem_15176 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => h_step_hyp_59318) (fun _ => h_le_hyp_13186) (fun _ => h_log_le_hyp_348) hM
  have h_lt_hyp_434 := CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => MatrixLinearNs900)
    (Q' := fun _ => Q) (g := fun α : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (primeDef_168 v)) core_arithmetic_eq_lem_15176 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => h_eq_hyp_4784) (fun _ => h_step_hyp_25724) hM
  have h_le_hyp_6448 : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_eq_hyp_6468 := witt_subspace_prop_lem_1006 h_eq_hyp_3016 le_rfl h_le_hyp_6448 le_rfl
  have h_eq_hyp_3088 := witt_subspace_prop_lem_1006 h_lt_hyp_434 le_rfl h_le_hyp_6448 le_rfl
  have h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) (some (primeDef_168 v)) (2 * r : ℝ≥0)
      (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_eq_hyp_6468 X hX
    simp only [ConvexMeasureNs1988.smul] at h
    rwa [one_smul] at h
  have hyR : PolynomialRingsNs52.WittSubspaceNs42 (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
      (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_eq_hyp_3088 X hX
    simp only [ConvexMeasureNs1988.smul] at h
    rwa [one_smul] at h
  have artin_galois_le_lem_3434 : ∀ φ, IsConvexMeasureEqPred56 sc.n (CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0)
      (fun α : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => convex_measure_prop_lem_784 (hst (φ, i)) _
  have key := ConvexMeasureNs1078.convex_measure_prop_of_log_card_lem_12 (σ := ArtinGaloisNs1314 Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self h_le_hyp_8702.le val_fld_5822) hM (fun _ => hq) (fun _ => h_le_hyp_7830)
    (fun _ => h_mem_hyp_746) (fun _ => h_log_le_hyp_948) hΛ hε (by positivity) ((div_le_one val_fld_2864).2 val_fld_5822)
    h_step_hyp_28618 hyR h_step_hyp_8448 hyS (fun P E E' h_step_hyp_336 => ConvexMeasureNs176.matrix_linear_prop_of_prime_zmod_lem_4 P sc.n _ artin_galois_le_lem_3434 h_step_hyp_336 _) hB
  have he1 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_14604 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ArtinGaloisNs2976
