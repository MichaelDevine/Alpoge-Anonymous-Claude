module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.CoreArithmetic.CoreArithmeticNs3924CoreArithmetic2512
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs792

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem matrix_linear_eq_lem_2092 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (A : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

theorem core_arithmetic_le_lem_6688 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u y ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have coreArithmeticDef_1016 : dist ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • y).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [matrix_linear_eq_lem_2092 ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem inj_lt_lem_10 {x y : w.A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : (x ⊞₂ y).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ y := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [FilteredRingGrading.convex_measure_eq_lem_6664, FilteredRingGrading.convex_measure_eq_lem_1062, hy, add_zero]

end ArtinDedekindLSeries.ConvexMeasureNs792

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs792

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem convex_measure_prop_of_inj_lem_24 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → ConvexMeasureNs1988 w Γ) {o : ℝ}
    (hz : ∀ v, WittSubspaceNs982 (z v) (R / t) o) (h_step_hyp_12176 : ∀ v, WittSubspaceNs982 (convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (z v))
      (convex_measure_prop_lem_130 (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318
  set F : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X with h_step_hyp_33128
  set S : ℝ := ∑ v, (ρ v : ℝ) with h_step_hyp_43226
  set CombinatoricsGraphNs172 : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with h_step_hyp_52168
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (CombinatoricsGraphNs172 : ℝ) = S := by rw [h_step_hyp_52168, h_step_hyp_43226]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' h_step_hyp_10352 using fun v => h_step_hyp_12176 v X hX
  obtain ⟨u₀, h_ne_zero_hyp_810, h_step_hyp_40600⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have h_step_hyp_46402 : (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X from rfl, one_smul]
  have h_step_hyp_7862 : ∀ v, (convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have polynomial_rings_exists_lem_126 : F.integrable_integral_eq_of_tendsto_lem = 0 := by
    have h := ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have matrix_linear_eq_lem_9940 : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := core_arithmetic_le_lem_6688 ht h_ne_zero_hyp_810 h_step_hyp_40600
    rwa [h_step_hyp_46402] at h
  obtain ⟨c, hcz, h_eq_hyp_9468⟩ := ArtinDedekindLSeries.CoreArithmeticNs3924.core_arithmetic_prop_lem_2512 (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = injDef_34 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', h_step_hyp_27502⟩ : ∃ D, D = injDef_34 hν t R (fun v => convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have h_step_hyp_12788 : ∀ v, D.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_step_hyp_25278 : ∀ v, D''.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [h_step_hyp_27502]; rfl
  have h_step_hyp_62804 : D''.g = D.g := by rw [hD, h_step_hyp_27502]; rfl
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (convex_measure_iff_lem_166).2 (D.int v)
    have h2 := (convex_measure_iff_lem_166).2 (c.int.smul (ρ v))
    have h3 := ConvexMeasureNs1194.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (convex_measure_iff_lem_166).1 h3
  let D' : ConvexMeasureNs2026.Data2 w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have h_witt_le_hyp : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (D.z v) := fun v => by
    rw [h_step_hyp_12788]; exact h_eq_hyp_9468 _ ((z v).fix X hX) R
  have val_fld_5684 : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := core_arithmetic_le_lem_6688 ht (hu' v) (h_step_hyp_10352 v)
    have e2 := core_arithmetic_le_lem_6688 ht (hu v) (hud v)
    rw [h_step_hyp_7862 v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5054, smul_smul, smul_smul, mul_comm]
    have matrix_linear_eq_lem_662 : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [h_step_hyp_12788, hcz]
      refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (Nat.cast_nonneg _)
    rw [h_step_hyp_25278]
    calc _ ≤ dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact matrix_linear_eq_lem_662)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => val_fld_5684 v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := matrix_linear_exists_lem_288
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 D'' D' h_step_hyp_62804 _ polynomial_rings_eq_lem_1442
  have prod_prop_lem := ConvexMeasureNs2026.sum_eq_lem_310 c D D' rfl h_witt_le_hyp ρ (fun v => rfl) _ polynomial_rings_eq_lem_1442
  have hA : dist (D''.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ CombinatoricsGraphNs172 • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ CombinatoricsGraphNs172 • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [prod_prop_lem]
      refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, zero_add, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, hcz, hSn]
      exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 hS
    have matrix_linear_eq_lem_8308 := dist_triangle (D''.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ CombinatoricsGraphNs172 • (t • F))
    nlinarith [core_arithmetic_eq_lem_3242.trans hsum]
  have h_eq_hyp_8354 : (CombinatoricsGraphNs172 • (t • F)).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, polynomial_rings_exists_lem_126, mul_zero, mul_zero]
  have mvpoly_poly_supp_mem_lem_114 : (CombinatoricsGraphNs172 / k) • F = ((k : ℝ≥0) * t)⁻¹ • (CombinatoricsGraphNs172 • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have core_arithmetic_eq_lem_4152 : (t : ℝ≥0) ≠ 0 := ht.ne'
    have matrix_linear_eq_lem_14132 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 := by rw [h_step_hyp_27502]; rfl
  have hR : (convex_measure_prop_lem_130 (CombinatoricsGraphNs172 / k) id (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 ⊞₂ (CombinatoricsGraphNs172 / k) • F := by rw [hD]; rfl
  rw [hL, hR, mvpoly_poly_supp_mem_lem_114, ← PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← inj_lt_lem_10 h_eq_hyp_8354, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ core_arithmetic_eq_lem_17526]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have witt_subspace_eq_lem_336 : 0 ≤ (t : ℝ) * o := mul_nonneg matrix_linear_exists_lem_1318.le ho
    have core_arithmetic_exists_lem_182 : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS witt_subspace_eq_lem_336
    nlinarith [mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) core_arithmetic_exists_lem_182, mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) witt_subspace_eq_lem_336,
      mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) hS, mul_nonneg core_arithmetic_exists_lem_758.le witt_subspace_eq_lem_336]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans hA) (inv_nonneg.2 core_arithmetic_eq_lem_17526.le)
    _ ≤ _ := key

end ArtinDedekindLSeries.CoreArithmeticNs32
