module
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureCard
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs2226ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs146SumExists286
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs120

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

def convexMeasureDef_544 (sc : CoreArithmeticNs3364) : CoreArithmeticNs3364 :=
  { sc with
    τ := sc.τ / sc.T
    core_arithmetic_lt_lem_244 := div_pos sc.core_arithmetic_lt_lem_244 (by linarith [sc.artin_galois_le_lem_1846])
    prop_fld_2020 := (div_le_self sc.core_arithmetic_lt_lem_244.le (by linarith [sc.artin_galois_le_lem_1846])).trans sc.prop_fld_2020 }

theorem convex_measure_prop_of_log_prime_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q artinGaloisDef_686 : ℕ} [NeZero Q] [NeZero artinGaloisDef_686]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.ConvexMeasureNs1206 sc Q s) (ζ : ZmodLogZmodStruct w sc artinGaloisDef_686 s)
    (h_step_hyp_56282 : (artinGaloisDef_686 : ℝ) * sc.T ^ 10 ≤ Q) (h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : ConvexMeasureNs1988 w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (h_coeff_eq_hyp_48 : Full.IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : towerBound → σ → ZMod Q} {Z : towerBound → σ → ZMod artinGaloisDef_686} (h_step_hyp_11636 : MatrixLinearNs1134 fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      tensorLiouvilleDef_126 (yp P E) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B) ≤
        A * tensorLiouvilleDef_126 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => s) E) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B) +
          δ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B)) :
    tensorLiouvilleDef_126 (ξ.Y fun o => IsZmodZmodEqPred20 (B o) (Z o)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have h_log_le_hyp_998 : 0 ≤ Real.log Q := Real.log_nonneg h_step_hyp_9322
  have val_fld_4070 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_sqrt_hyp_48 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
  have h_ne_zero_hyp_1336 : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_sum_hyp_338 : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := h_log_hyp_64.trans hrp
  have h_ne_zero_hyp_2002 : MatrixLinearNs1134 B := ((convex_measure_iff_lem_102 (E := B) (E' := Z)).1 h_step_hyp_11636).1
  have h_coeff_nat_deg_eq_hyp_2 : Loc B := h_ne_zero_hyp_2002.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [log_card_eq_lem_12 h_ne_zero_hyp_2002, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← h_sqrt_hyp_48]
    exact mul_le_mul hN hL h_log_le_hyp_998 (Real.sqrt_nonneg _)
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := convex_measure_eq_zero_lem_728 _
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ^ 2 = H B := convex_measure_eq_lem_5852 h_coeff_nat_deg_eq_hyp_2
    rw [← hH, ← h2, Real.sqrt_sq core_arithmetic_le_lem_1142]
  have prod_prop_lem : 10 * (convexMeasureDef_544 sc).Y ^ (convexMeasureDef_544 sc).n ≤ (convexMeasureDef_544 sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY val_fld_2864, mul_pos sc.core_arithmetic_lt_lem_244 h_lt_hyp_742]
  have hres : ∀ α, ∃ J' : w.ConvexMeasureNs1206 (convexMeasureDef_544 sc) Q s, J'.Y = (J α).Y := fun α =>
    CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.core_arithmetic_lt_lem_244.le (by linarith)) prod_prop_lem
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → towerBound → ZMod Q, X = fun α o => IsZmodZmodEqPred20 (B o) (Z o) α := ⟨_, rfl⟩
  have h_det_hyp_82 : MatrixLinearNs1134 fun o α => X α o := by
    have h := ConvexMeasureNs2226.ConvexMeasureNs146.convex_measure_eq_of_zmod_lem_468 h_step_hyp_11636 (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (convexMeasureDef_544 sc).Y ^ (convexMeasureDef_544 sc).n / Q) ≤ (convexMeasureDef_544 sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ h_lt_hyp_742 (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.core_arithmetic_lt_lem_244; positivity)
    exact (mul_le_mul_of_nonneg_left h1 val_fld_4070).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (convexMeasureDef_544 sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have prop_fld_1140 : 0 ≤ (ε + δ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := by positivity
  have key := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_of_card_zmod_lem_14 w (sc := convexMeasureDef_544 sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) h_det_hyp_82 hq'
    hN' h_coeff_nat_deg_eq_hyp_2 hHT (ξ.Y fun o => IsZmodZmodEqPred20 (B o) (Z o)) hA prop_fld_1140 ?_
  swap
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h_coeff_eq_hyp_48 _ (by rw [hX] at h_det_hyp_82; exact h_det_hyp_82)) hε ?_
    intro P h_step_hyp_36616 h_step_hyp_33314 E h_step_hyp_57612 h_le_hyp_11748
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
    have hd : dist (w.A.primeDef_126 P (ξ.Y fun o => IsZmodZmodEqPred20 (B o) (Z o))) ((w.core P).convexMeasureDef_4 (yp P fun o α => E α o)) ≤ ε :=
      h_step_hyp_33314 (fun o α => E α o) h_step_hyp_57612 fun α => by rw [hX] at h_le_hyp_11748; exact h_le_hyp_11748 α
    have hyp := hP P h_step_hyp_36616 h7 (fun o α => E α o) h_step_hyp_57612
    have hrf : w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B := convex_measure_eq_lem_3152 P h_coeff_nat_deg_eq_hyp_2
    have h_le_hyp_10786 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := by
      rw [← hrf, MatrixLinearNs110.convex_measure_eq_lem_3584]
    have h_step_hyp_54628 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := by
      have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B) ^ 2 = H B := convex_measure_eq_lem_5852 h_coeff_nat_deg_eq_hyp_2
      have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ^ 2 = H B := convex_measure_eq_lem_5852 h_coeff_nat_deg_eq_hyp_2
      rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B)), ← Real.sqrt_sq core_arithmetic_le_lem_1142, h1, h2]
    have h_mem_hyp_1054 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (E α)) =
        (w.core P).convexMeasureDef_4 (ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7, ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
    have hi1 : tensorLiouvilleDef_126 ((w.core P).convexMeasureDef_4 (yp P fun o α => E α o)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B) =
        tensorLiouvilleDef_126 (yp P fun o α => E α o) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B) := by
      rw [← (w.core P).convex_measure_iff_lem_276 h_coeff_nat_deg_eq_hyp_2, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
    have norm_le_lem_352 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B) =
        tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B) := by
      rw [h_mem_hyp_1054, ← (w.core P).convex_measure_iff_lem_276 h_coeff_nat_deg_eq_hyp_2, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
    have L := CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B) (w.A.primeDef_126 P (ξ.Y fun o => IsZmodZmodEqPred20 (B o) (Z o)))
      ((w.core P).convexMeasureDef_4 (yp P fun o α => E α o))
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [h_le_hyp_10786] at L'
    have m := mul_le_mul_of_nonneg_left hd core_arithmetic_le_lem_1142
    show tensorLiouvilleDef_126 (w.A.primeDef_126 P (ξ.Y fun o => IsZmodZmodEqPred20 (B o) (Z o))) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B) ≤
      A * tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B) +
        (ε + δ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
    rw [norm_le_lem_352]
    rw [hi1] at L'
    rw [h_step_hyp_54628] at hyp
    nlinarith [L', hyp, m]
  have h_eq_hyp_3608 : w.IsZmodEqPred2 J' X = w.IsZmodEqPred2 (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, hJ', hX]
    rfl
  have h_step_hyp_16638 : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := ConvexMeasureNs2226.convex_measure_prop_of_log_zmod_lem_12 h_step_hyp_56282 h_step_hyp_16638 J ζ h_step_hyp_11636
  rw [h_eq_hyp_3608] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (convexMeasureDef_544 sc).e = sc.e := rfl
  have h_step_hyp_26376 : (convexMeasureDef_544 sc).T = sc.T := rfl
  rw [he, h_step_hyp_26376] at key
  rw [h_ne_zero_hyp_980] at key hm
  have log_height_le_lem_26 : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, log_height_le_lem_26]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs120
