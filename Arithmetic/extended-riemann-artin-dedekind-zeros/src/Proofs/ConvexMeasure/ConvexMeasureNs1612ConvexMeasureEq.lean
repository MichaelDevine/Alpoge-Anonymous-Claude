module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1612

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_3996 {u : w.A.M.F} {R : ℕ} (hu : ConvexMeasureExactNs u (R : ℝ)) :
    u.convex_measure_le_lem_8 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem convex_measure_prop_lem_1736 {u : w.A.M.F} {R : ℝ} (hu : ConvexMeasureExactNs u R) {t : ℝ≥0} (ht : t ≠ 0) :
    ConvexMeasureExactNs (t • u) (t * R) := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, neg_div, mul_div_cancel_left₀ _ matrix_linear_exists_lem_1318.ne']
    exact h1
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ matrix_linear_exists_lem_1318, mul_comm]
    exact ha

theorem convex_measure_le_lem_1512 {u x : w.A.M.F} {R : ℕ} (hu : ConvexMeasureExactNs u (R : ℝ)) :
    dist x (x.convex_measure_le_lem_8 (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul u x
  rw [convex_measure_eq_lem_3996 hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.convex_measure_le_lem_8 (R : ℝ≥0)), dist_comm x u]

theorem convex_measure_le_lem_3468 (R : ℕ) (x : w.A.M.F) :
    dist x (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) ≤ dist x (x.convex_measure_le_lem_8 (R : ℝ≥0)) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have coreArithmeticDef_1016 : dist (x.convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (x.convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x)]

theorem core_arithmetic_le_lem_6688 (y : ConvexMeasureNs1988 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : WittSubspaceNs982 y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    dist (t • y.Y X) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have matrix_linear_exists_lem_1318 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have matrix_linear_mem_lem_1702 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : ConvexMeasureExactNs (t • u) (R : ℝ) := by
    have := convex_measure_prop_lem_1736 hu matrix_linear_exists_lem_1318
    rwa [mul_div_cancel₀ _ matrix_linear_mem_lem_1702.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ matrix_linear_mem_lem_1702.ne'
  have h1 := convex_measure_le_lem_1512 (x := t • y.Y X) hu'
  have h2 := convex_measure_le_lem_3468 R (t • y.Y X)
  linarith


open ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_eq_of_inj_lem_40 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (D : ConvexMeasureNs2026.Data2 w.A.M k) (hD : ∀ u, D.g u = convexMeasureDef_306 (ν u)) :
    (PolynomialRingsNs52.injDef_72 hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [PolynomialRingsNs52.injDef_72]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PolynomialRingsNs52.matrixDef_26, convexMeasureDef_306, matrixDetDef_40]

theorem inj_ne_lem_2 {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem convex_measure_prop_of_inj_lem_16 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : towerBound → Γ} {X : towerBound → Δ} (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X))
    (D₁ : ConvexMeasureNs2026.Data2 w.A.M k) (hg : ∀ u, D₁.g u = convexMeasureDef_306 (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y' v) R') (hA : ∀ v, ConvexMeasureConeNs2 A (y v))
    (hX : ∀ v, ConvexMeasureConeNs2 X (y' v)) :
    dist (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((PolynomialRingsNs52.injDef_72 hν y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) ⊞₂
        (PolynomialRingsNs52.injDef_72 hν y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := PolynomialRingsNs52.convex_measure_eq_of_inj_lem_10 hν (inj_ne_lem_2 hs) h_log_hyp_334 hy hy' hs' hA hX
  have h2 := ConvexMeasureNs2026.sum_le_lem_754 D₁ (PolynomialRingsNs52.injDef_72 hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (convex_measure_eq_of_inj_lem_40 hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((PolynomialRingsNs52.injDef_72 hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
    ((PolynomialRingsNs52.injDef_72 hν (fun v => y v ⊞₂ y' v) (R + R') hs').matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
    ((PolynomialRingsNs52.injDef_72 hν y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) ⊞₂ (PolynomialRingsNs52.injDef_72 hν y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))]

theorem sum_le_of_inj_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : ConvexMeasureNs2026.Data2 w.A.M k) (hg : ∀ u, D.g u = convexMeasureDef_306 (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) :
    dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((PolynomialRingsNs52.injDef_72 hν y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  ConvexMeasureNs2026.sum_le_lem_754 D (PolynomialRingsNs52.injDef_72 hν y R hy) (convex_measure_eq_of_inj_lem_40 hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem convex_measure_eq_of_zmod_lem_156 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)))
    (u : ℤ) (B' : towerBound → Box Q) (Z : towerBound → Box N) :
    (ConvexMeasureNs440.zmodDef_364 e J u N).Y (mvpoly_poly_eq_lem_28 B' Z) =
      (IsZmodZmodEqPred6 e J u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' := by
  simp [ConvexMeasureNs440.zmodDef_364, PolynomialRingsNs52.convex_measure_prop_lem_130, PolynomialRingsNs52.tensorLiouvilleDef_10]
  rfl


theorem convex_measure_prop_of_zmod_lem_136 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs440.zmodDef_364 e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : towerBound → Box Q) (Z : towerBound → Box N) (h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((IsZmodZmodEqPred6 e J u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
      (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') y' ≤ δ') :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ConvexMeasureNs440.zmodDef_364 e J u N).Y (mvpoly_poly_eq_lem_28 B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := core_arithmetic_le_lem_6688 (ConvexMeasureNs440.zmodDef_364 e J u N) ht hR (mvpoly_poly_eq_lem_28 B' Z) h_step_hyp_11636
  rw [dist_comm] at h1
  have h2 : dist (t • (ConvexMeasureNs440.zmodDef_364 e J u N).Y (mvpoly_poly_eq_lem_28 B' Z)) (t • (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) ≤ t * ε := by
    rw [convex_measure_eq_of_zmod_lem_156, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [convex_measure_eq_lem_5054]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ConvexMeasureNs440.zmodDef_364 e J u N).Y (mvpoly_poly_eq_lem_28 B' Z)))
    (t • (ConvexMeasureNs440.zmodDef_364 e J u N).Y (mvpoly_poly_eq_lem_28 B' Z)) (t • (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')),
    dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ConvexMeasureNs440.zmodDef_364 e J u N).Y (mvpoly_poly_eq_lem_28 B' Z)))
    (t • (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (y ⊞₂ y')]

section ArtinGaloisNs1522


open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666


theorem convex_measure_le_lem_1954 {Γ Δ : Type} {Z : towerBound → Γ} {B : towerBound → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.integrable_integral_eq_of_tendsto_lem = 0) (hc0 : c.integrable_integral_eq_of_tendsto_lem = 0) (ha : ConvexMeasureConeNs2 Z a) (hc : ConvexMeasureConeNs2 Z c) (hb : ConvexMeasureConeNs2 B b) (hF : ConvexMeasureConeNs2 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : tensorLiouvilleDef_126 (a ⊞₂ b) h ≤ tensorLiouvilleDef_126 a c + norm_integral_eq_of_measurable_lem (a ⊞₂ b) * ε := by
  have hN : ConvexMeasureConeNs14 a := convex_measure_mem_lem_406 w.A.prod ha0
  have h_le_hyp_4490 : ConvexMeasureConeNs14 c := convex_measure_mem_lem_406 w.A.prod hc0
  have h_ideal_eq_hyp_54 : ConvexMeasureConeNs14 (a ⊞₂ c) := convex_measure_mem_lem_406 w.A.prod (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, ha0, hc0, add_zero])
  have h1 := convex_measure_le_lem_3684 (a ⊞₂ b) h F
  have h2 := abs_le_lem_896 (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) hI hN h_le_hyp_4490 h_ideal_eq_hyp_54 ha hc hb hF).2.1
  have h4 := convex_measure_le_lem_3684 F a b
  have h7 := convex_measure_eq_zero_lem_192 (W := w.A.toConvexMeasureNs210) hI hN ha hF
  rw [convex_measure_eq_lem_500 F a, convex_measure_eq_lem_500 F b, convex_measure_eq_lem_500 F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (convex_measure_eq_zero_lem_728 (a ⊞₂ b))
  have core_arithmetic_eq_lem_23628 := (abs_le.mp h2).2
  linarith

theorem abs_le_lem_1836 {Γ Δ : Type} {Z : towerBound → Γ} {B : towerBound → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.integrable_integral_eq_of_tendsto_lem = 0) (ha : ConvexMeasureConeNs2 Z a.matrix_linear_eq_lem_3254) (hc : ConvexMeasureConeNs2 Z c) (hb : ConvexMeasureConeNs2 B b) (hF : ConvexMeasureConeNs2 B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    tensorLiouvilleDef_126 (a ⊞₂ b) h ≤ tensorLiouvilleDef_126 a c + norm_integral_eq_of_measurable_lem (a.matrix_linear_eq_lem_3254 ⊞₂ b) * ε + (norm_integral_eq_of_measurable_lem h + norm_integral_eq_of_measurable_lem c) * |a.integrable_integral_eq_of_tendsto_lem| := by
  have h0 := convex_measure_le_lem_1954 hI (FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.matrix_linear_eq_lem_3254 a = |a.integrable_integral_eq_of_tendsto_lem| := MatrixLinearNs370.ConvexMeasureNs64.abs_le_lem_2408 (convex_measure_eq_lem_2252 w.A) a
  have prod_prop_lem : dist (a ⊞₂ b) (a.matrix_linear_eq_lem_3254 ⊞₂ b) ≤ |a.integrable_integral_eq_of_tendsto_lem| := by
    have := convex_measure_eq_lem_7224 a b a.matrix_linear_eq_lem_3254 b
    rw [dist_self, add_zero, dist_comm a a.matrix_linear_eq_lem_3254, hd] at this
    exact this
  have h1 := abs_le_lem_896 h (a ⊞₂ b) (a.matrix_linear_eq_lem_3254 ⊞₂ b)
  have h2 := abs_le_lem_896 c a.matrix_linear_eq_lem_3254 a
  rw [convex_measure_eq_lem_500 h (a ⊞₂ b), convex_measure_eq_lem_500 h (a.matrix_linear_eq_lem_3254 ⊞₂ b)] at h1
  rw [convex_measure_eq_lem_500 c a.matrix_linear_eq_lem_3254, convex_measure_eq_lem_500 c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left prod_prop_lem (convex_measure_eq_zero_lem_728 h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem convex_measure_prop_lem_1786 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : towerBound → Γ} {Z : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B Z)) :
    Indep Z B :=
  (MatrixLinearNs1134.mvpoly_poly_val_le_lem h).symm


end ArtinGaloisNs1522

end ArtinDedekindLSeries.ConvexMeasureNs1612
