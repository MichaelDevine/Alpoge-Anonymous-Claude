module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
import Proofs.CoreArithmetic.ConvexMeasureNs606CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
import Proofs.MatrixLinear.HeightsCoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs152ZmodZmodEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}
variable {h_step_hyp_21710 Γ coreArithmeticDef_2398 : Type} [Fintype h_step_hyp_21710] [Fintype Γ] [Fintype coreArithmeticDef_2398] {k : ℕ} {ν : Fin k → ℤ}

private theorem convex_measure_le_lem_3934 (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + norm_integral_eq_of_measurable_lem F ^ 2 + 2 * tensorLiouvilleDef_126 x F - 2 * tensorLiouvilleDef_126 u F := by
  have h1 := abs_le_lem_16 u (x ⊞₂ F)
  have h2 := abs_le_lem_16 u x
  have h3 := convex_measure_le_lem_3988 x F
  have h4 := convex_measure_le_lem_3684 u x F
  nlinarith

private theorem convex_measure_eq_lem_5608 {Δ : Type} {Z : towerBound → Δ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) (R : ℕ) (t : ℝ≥0) :
    ConvexMeasureConeNs2 Z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) := by
  intro g hg
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.matrix_linear_eq_lem_120, ConvexMeasureNs534.artin_galois_prop_lem_1504, ← ConvexMeasureNs210.matrix_linear_eq_lem_120,
    ← ConvexMeasureNs210.convex_measure_eq_lem_14, smul_comm g t y, h g hg]

private theorem convex_measure_eq_of_inj_lem_48 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : ConvexMeasureNs2026.ConvexMeasureNs836 L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
      (fun _ => L) R (fun _ => hL)).matrixLinearDef_38.convex_measure_eq_lem_120 p = (k : ℝ≥0) • L := by
  set D := matrixDetDef_40 (A := w.A) (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.mass_2 = 1 := convex_measure_eq_lem_2252 w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with h_step_hyp_57466
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, matrixDetDef_40, matrixDef_26, ConvexMeasureNs2026.matrixDef_26, N, ]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ k * norm_integral_eq_of_measurable_lem L := by
    have h1 := (Heights.sum_le_of_inj_lem_18 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [Heights.core_arithmetic_eq_lem_24462 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, tensorLiouvilleDef_126 (D.z v) L ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) L := ConvexMeasureNs2026.nat_deg_exists_lem_2 D p hp L
  have hsum : ∑ v, tensorLiouvilleDef_126 (D.z v) L = k * norm_integral_eq_of_measurable_lem L ^ 2 := by
    have hz : ∀ v, tensorLiouvilleDef_126 (D.z v) L = norm_integral_eq_of_measurable_lem L ^ 2 := fun _ => convex_measure_eq_zero_lem_266 L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := abs_le_lem_16 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((k : ℝ≥0) • L)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064] at hd
  have hF0 := convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h_le_hyp_4022 := convex_measure_eq_zero_lem_728 L
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 ≤ (k * norm_integral_eq_of_measurable_lem L) ^ 2 := pow_le_pow_left₀ hF0 h_step_hyp_16176 2
  have hle : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem matrix_linear_eq_lem_2092 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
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

private theorem matrix_linear_le_lem_1604 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [matrix_linear_eq_lem_2092 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)), dist_comm (t • u) (t • x)]


private theorem convex_measure_le_lem_2582 (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • x)) (t • x) ≤ 2 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  obtain ⟨n, hn⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (n : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 n (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 n (t • x)) ((t • x).convex_measure_le_lem_8 (n : ℝ≥0)) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 n (t • x)) ((t • x).convex_measure_le_lem_8 (n : ℝ≥0)),
    dist_comm ((t • x).convex_measure_le_lem_8 (n : ℝ≥0)) (t • x)]

private theorem abelian_heights_le_of_log_lem_6 {D d h_step_hyp_52440 e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (h_ne_zero_hyp_980 : 0 ≤ h_step_hyp_52440) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ h_step_hyp_52440 + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + h_step_hyp_52440 ^ 2 + 2 * e₁ - 2 * h_step_hyp_52440 ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (h_step_hyp_52440 + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have core_arithmetic_eq_lem_1284 : 0 < 1 / t := by positivity
  have polynomial_rings_eq_lem_496 : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set CoreArithmeticNs2740 := √(b * (h_step_hyp_52440 + 1)) with hS2
  have h_le_hyp_10120 : 0 ≤ S1 := Real.sqrt_nonneg _
  have h_le_hyp_4048 : 0 ≤ CoreArithmeticNs2740 := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have h_le_hyp_9612 : CoreArithmeticNs2740 ^ 2 = b * (h_step_hyp_52440 + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have h_le_hyp_7908 : d ^ 2 ≤ (h_step_hyp_52440 + a) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
  have val_fld_5152 : D ^ 2 ≤ (100 * (b + S1 + CoreArithmeticNs2740)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * h_step_hyp_52440 + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * h_step_hyp_52440 ≤ 32 * (b * h_step_hyp_52440) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * h_step_hyp_52440 ≤ CoreArithmeticNs2740 ^ 2 := by rw [h_le_hyp_9612]; nlinarith
    nlinarith [mul_nonneg polynomial_rings_eq_lem_496.le h_le_hyp_10120, mul_nonneg polynomial_rings_eq_lem_496.le h_le_hyp_4048, mul_nonneg h_le_hyp_10120 h_le_hyp_4048]
  have h_step_hyp_14068 : 0 ≤ 100 * (b + S1 + CoreArithmeticNs2740) := by positivity
  have h_prod_le_hyp_10 : D ≤ 100 * (b + S1 + CoreArithmeticNs2740) := by
    by_contra h
    have h' : 100 * (b + S1 + CoreArithmeticNs2740) < D := lt_of_not_ge h
    nlinarith
  have h_zmod_eq_hyp_14 : 100 * (e₀ + S1 + CoreArithmeticNs2740 + o + 1 / t) = 100 * (b + S1 + CoreArithmeticNs2740) := by rw [hb]; ring
  rw [h_zmod_eq_hyp_14]
  exact h_prod_le_hyp_10

theorem convex_measure_prop_of_inj_lem_36 (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → ConvexMeasureNs1988 w h_step_hyp_21710) (h_step_hyp_62758 : Fin k → ConvexMeasureNs1988 w Γ) (j : coreArithmeticDef_2398 × Γ → h_step_hyp_21710)
    (hj : CoreArithmeticNs118 j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, WittSubspaceNs982 (ξ v) (R / t) o)
    (h_ne_zero_hyp_416 : ∀ v, WittSubspaceNs982 (h_step_hyp_62758 v) (R / t) o) {B : towerBound → coreArithmeticDef_2398} {X : towerBound → Γ} (hBX : MatrixLinearNs1134 fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
      ((h_step_hyp_62758 v).Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ e₀)
    (h₁ : tensorLiouvilleDef_126 ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ).Y fun o => j (B o, X o)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ e₁) :
    dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
      ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R h_step_hyp_62758).Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) + 1)) + o + 1 / t) := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 hBX
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => j (B o, X o) := convex_measure_eq_lem_5558 hj _ hBX
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := matrix_linear_exists_lem_288.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with h_step_hyp_33128
  set Z : towerBound → h_step_hyp_21710 := fun o => j (B o, X o) with h_step_hyp_32496
  obtain ⟨R', hR'⟩ := convex_measure_le_lem_2582 F t
  set MatrixLinearNs1342 := ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • F) with h_step_hyp_32866
  set h_eq_hyp_7516 : Fin k → w.A.M.F := fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (h_step_hyp_62758 v).Y X) with h_step_hyp_33660
  have hL : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z IsConvexMeasureExistsPred82
    exact matrix_linear_le_lem_1604 ht hu hud
  have h_le_hyp_4022 : ∀ v, dist (h_eq_hyp_7516 v) (t • (h_step_hyp_62758 v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := h_ne_zero_hyp_416 v X hX
    exact matrix_linear_le_lem_1604 ht hu hud
  have val_fld_5684 : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y Z)) (MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) ≤
      t * (norm_integral_eq_of_measurable_lem F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (h_step_hyp_62758 v).Y X) ≤ norm_integral_eq_of_measurable_lem F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (h_step_hyp_62758 v).Y X)
      rw [convex_measure_le_lem_3588, convex_measure_eq_lem_5090 F] at h
      rw [convex_measure_eq_lem_5090 F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (h_step_hyp_62758 v).Y X) ≤ t * (norm_integral_eq_of_measurable_lem F + e₀) := by
      rw [← convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (h_step_hyp_62758 v).Y X) (MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (h_step_hyp_62758 v).Y X)]
      exact add_le_add hR' (h_le_hyp_4022 v)
    have h4 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (h_step_hyp_62758 v).Y X) (MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v)
    linarith [hL v]

  have hsL : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) (R' + R) := fun v =>
    ConvexMeasureNs606.core_arithmetic_prop_lem_2384 (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _) (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with h_step_hyp_4582
  set f := (injDef_34 hν t R ξ Z).matrixLinearDef_38.convex_measure_eq_lem_120 q with h_step_hyp_24744
  set linear_recurrence_eq_lem_96 := (injDef_34 hν t R h_step_hyp_62758 X).matrixLinearDef_38.convex_measure_eq_lem_120 q with h_step_hyp_38008
  have h_eq_hyp_8034 := ConvexMeasureNs2026.sum_le_lem_754 (injDef_34 hν t R ξ Z)
    (injDef_72 hν (fun v => MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) (R' + R) hsL) rfl q polynomial_rings_eq_lem_1442
  have matrix_linear_le_lem_250 := convex_measure_eq_of_inj_lem_10 hν matrix_linear_exists_lem_288 (A := B) (X := X) hBX (y := fun _ => MatrixLinearNs1342) (y' := h_eq_hyp_7516)
    (R := R') (R' := R) (fun _ => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _) (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _) hsL
    (fun _ => convex_measure_eq_lem_5608 (convex_measure_eq_lem_6708 hB.1) R' t) (fun v => convex_measure_eq_lem_5608 ((h_step_hyp_62758 v).fix X hX) R t)
  have hconst : (injDef_72 hν (fun _ => MatrixLinearNs1342) R' (fun _ => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _)).matrixLinearDef_38.convex_measure_eq_lem_120 q =
      (k : ℝ≥0) • MatrixLinearNs1342 := convex_measure_eq_of_inj_lem_48 hν MatrixLinearNs1342 R' (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _) polynomial_rings_eq_lem_1442
  rw [hconst] at matrix_linear_le_lem_250
  have hsum : ∑ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y Z)) (MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) ≤
      k * (t * (norm_integral_eq_of_measurable_lem F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => val_fld_5684 v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have h_step_hyp_17814 : dist f ((injDef_72 hν (fun v => MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) (R' + R) hsL).matrixLinearDef_38.convex_measure_eq_lem_120 q) ≤
      k * (t * (norm_integral_eq_of_measurable_lem F + e₀) + 4 * (t * o) + 4) := le_trans h_eq_hyp_8034 hsum
  have h_step_hyp_26934 : dist f ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96) ≤ k * (t * (norm_integral_eq_of_measurable_lem F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((injDef_72 hν (fun v => MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) (R' + R) hsL).matrixLinearDef_38.convex_measure_eq_lem_120 q)
      ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96)
    have h' : dist ((injDef_72 hν (fun v => MatrixLinearNs1342 ⊞₂ h_eq_hyp_7516 v) (R' + R) hsL).matrixLinearDef_38.convex_measure_eq_lem_120 q) ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96) ≤ 10 * k :=
      matrix_linear_le_lem_250
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with h_step_hyp_2560
  set c := (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ).Y Z with h_step_hyp_53444
  set c0 := (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R h_step_hyp_62758).Y X with h_step_hyp_19716
  have hc : c = s • f.matrix_linear_eq_lem_3254 := rfl
  have hc0 : c0 = s • linear_recurrence_eq_lem_96.matrix_linear_eq_lem_3254 := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [h_step_hyp_2560, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96) = t⁻¹ • MatrixLinearNs1342 ⊞₂ s • linear_recurrence_eq_lem_96 := by
    rw [convex_measure_eq_lem_5054, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • MatrixLinearNs1342 ⊞₂ s • linear_recurrence_eq_lem_96).matrix_linear_eq_lem_3254 ≤ s * dist f ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96) := by
    rw [hc, ← FilteredRingGrading.abs_eq_lem_792, ← hM]
    refine (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have h_le_hyp_10988 : c0 = (s • linear_recurrence_eq_lem_96).convex_measure_eq_lem_126 (-(s • linear_recurrence_eq_lem_96).integrable_integral_eq_of_tendsto_lem) := by
    rw [hc0, ← FilteredRingGrading.abs_eq_lem_792]
    rfl
  have h_mem_hyp_3636 : (t⁻¹ • MatrixLinearNs1342 ⊞₂ s • linear_recurrence_eq_lem_96).matrix_linear_eq_lem_3254 = (t⁻¹ • MatrixLinearNs1342 ⊞₂ c0).matrix_linear_eq_lem_3254 := by
    rw [h_le_hyp_10988, convex_measure_eq_lem_5090 (t⁻¹ • MatrixLinearNs1342) ((s • linear_recurrence_eq_lem_96).convex_measure_eq_lem_126 _), FilteredRingGrading.convex_measure_eq_lem_6664, FilteredRingGrading.convex_measure_eq_lem_6644 hm,
      convex_measure_eq_lem_5090 (t⁻¹ • MatrixLinearNs1342) (s • linear_recurrence_eq_lem_96)]
  have h_sum_zmod_hyp : (c0 ⊞₂ F).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R h_step_hyp_62758).mean X hX, h_step_hyp_33128, CombinatoricsGraphNs152.combinatorics_graph_eq_zero_lem_178 _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).matrix_linear_eq_lem_3254 = c0 ⊞₂ F := by
    have h := MatrixLinearNs370.ConvexMeasureNs64.abs_le_lem_2408 hm (c0 ⊞₂ F)
    rw [h_sum_zmod_hyp, abs_zero] at h
    exact dist_eq_zero.1 h
  have h_mem_hyp_2840 : dist (t⁻¹ • MatrixLinearNs1342) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist MatrixLinearNs1342 (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have core_arithmetic_eq_lem_23628 : dist (t⁻¹ • MatrixLinearNs1342 ⊞₂ s • linear_recurrence_eq_lem_96).matrix_linear_eq_lem_3254 (c0 ⊞₂ F) ≤ 2 / t := by
    rw [h_mem_hyp_3636, ← hT, convex_measure_eq_lem_5090 c0 F]
    refine (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ?_
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_mem_hyp_2840
  have h_card_hyp_30 : dist c (c0 ⊞₂ F) ≤ norm_integral_eq_of_measurable_lem F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96) ≤ norm_integral_eq_of_measurable_lem F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • MatrixLinearNs1342 ⊞₂ linear_recurrence_eq_lem_96)
          ≤ (s : ℝ) * (k * (t * (norm_integral_eq_of_measurable_lem F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left h_step_hyp_26934 s.2
        _ = norm_integral_eq_of_measurable_lem F + e₀ + 4 * o + 14 / t := by
            rw [h_step_hyp_2560]
            push_cast
            field_simp
            ring
    have h_norm_lt_hyp_22 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • MatrixLinearNs1342 ⊞₂ s • linear_recurrence_eq_lem_96).matrix_linear_eq_lem_3254 (c0 ⊞₂ F)]
  have h_step_hyp_49200 : tensorLiouvilleDef_126 c0 F = 0 := (convex_measure_eq_zero_lem_106 h_step_hyp_26658.symm ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R h_step_hyp_62758).fix X hX)).2
  have h_le_hyp_7100 : norm_integral_eq_of_measurable_lem F ^ 2 ≤ tensorLiouvilleDef_126 (c0 ⊞₂ F) F := by
    have h := convex_measure_le_lem_3684 F c0 F
    rw [convex_measure_eq_lem_500 F c0, h_step_hyp_49200, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 F (c0 ⊞₂ F)] at h
    linarith
  have hcone := convex_measure_le_lem_3934 (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact abelian_heights_le_of_log_lem_6 (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (convex_measure_eq_zero_lem_728 F)
    he₀ ho matrix_linear_exists_lem_1318 dist_nonneg (by rw [dist_comm]; exact h_card_hyp_30) (by linarith)

end ArtinDedekindLSeries.ConvexMeasureNs1482
