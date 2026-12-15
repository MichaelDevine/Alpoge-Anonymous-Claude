module
public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart5
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.CoreArithmetic.AnalyticZeroFreeExpPrimeLe
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2710
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem artin_galois_le_lem_1460 (sc : CoreArithmeticNs3364) (hω : w.ArtinGaloisNs846 sc.ω) (hc : w.artinGaloisDef_1328 ≤ sc.T) {x y : w.W.M.F} (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0)
    (hy0 : y.integrable_integral_eq_of_tendsto_lem = 0) (hx : w.ConvexMeasureNs14 x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.ConvexMeasureNs14 y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.ConvexMeasureNs14 (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.ConvexMeasureNs2124 sc.e fun P => dist (w.zmodZmodDef P (x ⊞₂ y)) (w.zmodZmodDef P x ⊞₂ w.zmodZmodDef P y) ≤ 2 * sc.e := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one h_lt_hyp_1728]; linarith)
  have hG : 100 ≤ sc.G := hT.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ sc.G := hc.trans h_step_hyp_47444
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  set e₀ := sc.e / sc.T ^ 2 with h_step_hyp_49440
  set S : ℝ := 2 * (sc.G + 2) with h_step_hyp_43226
  have he₀ : 0 < e₀ := by positivity
  have val_fld_6406 : 10000 ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_3900 : e₀ ≤ 1 := by rw [h_step_hyp_49440, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [h_step_hyp_43226]; positivity
  have h_step_hyp_6958 : 2 * S ≤ 5 * sc.G := by rw [h_step_hyp_43226]; linarith
  have val_fld_3972 : S ≤ 3 * sc.G := by rw [h_step_hyp_43226]; linarith
  have polynomial_rings_eq_lem_774 : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg polynomial_rings_eq_lem_774
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos polynomial_rings_eq_lem_774)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [h_step_hyp_49440, div_div_eq_mul_div]
    have h_step_hyp_26376 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ h_lt_hyp_1728.le h_step_hyp_47444 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul h_step_hyp_6958 h_step_hyp_26376 (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.artinGaloisDef_1328 * 2 * S * Real.log (2 * S / e₀) with h_step_hyp_47006
  have h_ne_zero_hyp_280 : 0 ≤ H := by rw [h_step_hyp_47006]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have val_fld_3692 : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.artinGaloisDef_1328 * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.artinGaloisDef_1328 * 2 * S = w.artinGaloisDef_1328 * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul polyCoeffSumDef_2       h_step_hyp_6958 (by positivity) h_ne_zero_hyp_1506.le
    have hb : w.artinGaloisDef_1328 * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [h_step_hyp_47006]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.prop_fld_1558
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self h_ne_zero_hyp_1506.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have core_arithmetic_prop_lem_2620 : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have h_dvd_hyp_98 : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul h_dvd_hyp_98 hH h_ne_zero_hyp_280 (by positivity)
      exact mul_le_mul (hdc.trans polyCoeffSumDef_2) core_arithmetic_prop_lem_2620 (by positivity) h_ne_zero_hyp_1506.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have h_le_hyp_11598 : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := h_le_hyp_11598
  have hsum := w.convex_measure_eq_of_log_card_lem_10 (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) h_ne_zero_hyp_1506.le he₀ h_le_hyp_3900 he (by rw [h_step_hyp_43226]; push_cast; ring)
    (by push_cast; exact hΛ)
  have prod_prop_lem : (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [AnalyticZeroFree.core_arithmetic_eq_lem_20874]; simp
  have h_step_hyp_59748 : ∀ P, (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.zmodZmodDef P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.zmodZmodDef P x ⊞₂ w.zmodZmodDef P y := fun P => by rw [AnalyticZeroFree.core_arithmetic_eq_lem_20874]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have h_le_hyp_9596 : 40 / sc.T ≤ 1 := by rw [div_le_one h_lt_hyp_1728]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [h_step_hyp_49440, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) h_le_hyp_9596
  have h_exp_le_hyp_114 : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have h_lt_hyp_1960 := hH
  rw [h_step_hyp_47006] at h_lt_hyp_1960
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos h_ne_zero_hyp_1506 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [prod_prop_lem] at h1
    exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [prod_prop_lem, h_step_hyp_59748] at hP
    linarith
end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2710
