module
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ConvexMeasureNs1802ConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
import Proofs.MatrixLinear.AnalyticZeroFreeMatrixDet34
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1612

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_prop_lem_374 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} {Z : towerBound → Γ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) (A : ℕ) :
    ConvexMeasureConeNs2 Z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  calc w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A y) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 A (w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) :=
        ConvexMeasureNs534.artin_galois_prop_lem_1504 _ _ A _
    _ = ConvexMeasureNs2026.convex_measure_eq_lem_3002 A y := by rw [e]

theorem convex_measure_eq_lem_5590 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} {Z : towerBound → Γ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z y.matrix_linear_eq_lem_3254 := by
  intro g hg
  have e : g • y = y := h g hg
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  show w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)) = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)
  rw [ConvexMeasureNs210.convex_measure_eq_lem_1200, e]

theorem convex_measure_eq_of_inj_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (y u) R) :
    (PolynomialRingsNs52.injDef_72 hν y R hy).g = fun u => convexMeasureDef_306 (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PolynomialRingsNs52.injDef_72, matrixDetDef_40, PolynomialRingsNs52.matrixDef_26, convexMeasureDef_306, matrixMatrixDef_262]

theorem convex_measure_prop_of_inj_lem_32 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : towerBound → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (y u) R) (IsConvexMeasureExistsPred82 : ∀ u, ConvexMeasureConeNs2 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : ConvexMeasureConeNs2 Z ((PolynomialRingsNs52.injDef_72 hν y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => IsConvexMeasureExistsPred82 u g hg
  have hgy : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (g • y u) R := fun u => by rw [IsConvexMeasureExistsPred82 u g hg]; exact hy u
  have h := ArtinDedekindLSeries.ConvexMeasureNs1802.convex_measure_eq_of_matrix_det_lem (fun u => PolynomialRingsNs52.matrixDef_26 (ν u)) (fun u => PolynomialRingsNs52.det_inj_ne_zero_lem_2 (ν u))
    (PolynomialRingsNs52.convex_measure_ne_of_inj_lem hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (y' u) R), y' = y →
      (matrixDetDef_40 (fun u => PolynomialRingsNs52.matrixDef_26 (ν u)) (fun u => PolynomialRingsNs52.det_inj_ne_zero_lem_2 (ν u)) (PolynomialRingsNs52.convex_measure_ne_of_inj_lem hν) y' R h').matrixLinearDef_38.convex_measure_eq_lem_120 p =
        (matrixDetDef_40 (fun u => PolynomialRingsNs52.matrixDef_26 (ν u)) (fun u => PolynomialRingsNs52.det_inj_ne_zero_lem_2 (ν u)) (PolynomialRingsNs52.convex_measure_ne_of_inj_lem hν) y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem core_arithmetic_le_lem_3784 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : towerBound → Γ} {Z : towerBound → Δ} (h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B Z))
    (D D₁ : ConvexMeasureNs2026.Data2 w.A.M K) (h_eq_hyp_986 : ∀ u, D.g u = convexMeasureDef_306 (ν u)) (h_step_hyp_13426 : ∀ u, D₁.g u = convexMeasureDef_306 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, ConvexMeasureConeNs2 Z (P u)) (hQ : ∀ u, ConvexMeasureConeNs2 B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (h_eq_hyp_2230 : ConvexMeasureConeNs2 Z c) (hc0 : c.integrable_integral_eq_of_tendsto_lem = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ ε) :
    tensorLiouvilleDef_126 (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) x ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) c +
      norm_integral_eq_of_measurable_lem x * (K * (δ₁ + 4) + 10 * K) + norm_integral_eq_of_measurable_lem c * (K * (δ₀ + 2)) +
      (norm_integral_eq_of_measurable_lem (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
  classical
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : MatrixLinearNs1134 B := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_11636
  choose abelianHeightsDef_526 hr0 using fun u => ConvexMeasureNs966.convex_measure_le_lem_3868 w (P u)
  choose r1 hr1 using fun u => ConvexMeasureNs966.convex_measure_le_lem_3868 w (Q u)
  set R₀ : ℕ := Finset.univ.sup abelianHeightsDef_526 with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (P u) with h_step_hyp_44200
  set b : Fin K → w.A.M.F := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₁ (Q u) with h_step_hyp_54758
  have hia : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (a u) R₀ := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R₀ _
  have hib : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (b u) R₁ := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R₁ _
  have h_step_hyp_50002 : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (b u ⊞₂ a u) (R₁ + R₀) := fun u => ConvexMeasureNs2026.ConvexMeasureNs836.box (hib u) (hia u)
  have matrix_eq_lem_2288 : ∀ u, ConvexMeasureConeNs2 Z (a u) := fun u => convex_measure_prop_lem_374 (hP u) R₀
  have hfb : ∀ u, ConvexMeasureConeNs2 B (b u) := fun u => convex_measure_prop_lem_374 (hQ u) R₁
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have matrix_linear_le_lem_250 : dist ((PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
      ((PolynomialRingsNs52.injDef_72 hν b R₁ hib).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) ⊞₂ (PolynomialRingsNs52.injDef_72 hν a R₀ hia).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using PolynomialRingsNs52.convex_measure_eq_of_inj_lem_10 hν matrix_linear_exists_lem_288 h_step_hyp_11636 hib hia h_step_hyp_50002 hfb matrix_eq_lem_2288
  set F₁ := D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF₁
  set F := D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF
  set F₂ := (PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF₂
  set F' := (PolynomialRingsNs52.injDef_72 hν b R₁ hib).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF'
  set F₀ := (PolynomialRingsNs52.injDef_72 hν a R₀ hia).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF₀
  set y := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hy
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := ConvexMeasureNs2026.sum_le_lem_754 D₁ (PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002)
      (by rw [convex_measure_eq_of_inj_lem_2]; funext u; exact h_step_hyp_13426 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (P u) (Q u) (a u) (b u)
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_hyp_2356 : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := ConvexMeasureNs2026.sum_le_lem_754 (PolynomialRingsNs52.injDef_72 hν a R₀ hia) D
      (by rw [convex_measure_eq_of_inj_lem_2]; funext u; exact (h_eq_hyp_986 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((PolynomialRingsNs52.injDef_72 hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have matrix_linear_eq_lem_9940 := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
    linarith [dist_triangle F₁ F₂ z₂]
  have h_step_hyp_24218 : ConvexMeasureConeNs2 B F' := convex_measure_prop_of_inj_lem_32 hν b R₁ hib hfb hp0
  have h_step_hyp_49872 : ConvexMeasureConeNs2 Z F₀ := convex_measure_prop_of_inj_lem_32 hν a R₀ hia matrix_eq_lem_2288 hp0
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 := by simpa using ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) 1 B hB
  have hfy : ConvexMeasureConeNs2 B y := by simpa using ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) 1 B hB
  have hN := convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) hind (x := F'.matrix_linear_eq_lem_3254) (x' := y) (y := F₀.matrix_linear_eq_lem_3254) (y' := c)
    (convex_measure_eq_lem_3976 (FilteredRingGrading.convex_measure_eq_zero_lem_532 hm F')) (convex_measure_eq_lem_3976 hy0)
    (convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, hy0]; ring)) (convex_measure_eq_lem_5590 h_step_hyp_24218) hfy (convex_measure_eq_lem_5590 h_step_hyp_49872) h_eq_hyp_2230
  have h_mem_hyp_3636 : (F' ⊞₂ F₀).matrix_linear_eq_lem_3254 = F'.matrix_linear_eq_lem_3254 ⊞₂ F₀.matrix_linear_eq_lem_3254 := by
    show (F' ⊞₂ F₀).convex_measure_eq_lem_126 (-(F' ⊞₂ F₀).integrable_integral_eq_of_tendsto_lem) = F'.convex_measure_eq_lem_126 (-F'.integrable_integral_eq_of_tendsto_lem) ⊞₂ F₀.convex_measure_eq_lem_126 (-F₀.integrable_integral_eq_of_tendsto_lem)
    rw [FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 F' (F₀.convex_measure_eq_lem_126 _), FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 F₀ F',
      FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062]
    congr 1
    ring
  have h_step_hyp_59008 : (y ⊞₂ c).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy0, hc0]; ring
  have h4 : tensorLiouvilleDef_126 z₂ (c ⊞₂ y) = tensorLiouvilleDef_126 F₀ c + tensorLiouvilleDef_126 F' y := by
    have e1 : tensorLiouvilleDef_126 z₂ (c ⊞₂ y) = tensorLiouvilleDef_126 z₂.matrix_linear_eq_lem_3254 (y ⊞₂ c) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 c y]
      show tensorLiouvilleDef_126 z₂ (y ⊞₂ c) = tensorLiouvilleDef_126 (z₂.convex_measure_eq_lem_126 (-z₂.integrable_integral_eq_of_tendsto_lem)) (y ⊞₂ c)
      rw [FilteredRingGrading.convex_measure_eq_lem_1172, h_step_hyp_59008]; ring
    have e2 : tensorLiouvilleDef_126 F'.matrix_linear_eq_lem_3254 y = tensorLiouvilleDef_126 F' y := by
      show tensorLiouvilleDef_126 (F'.convex_measure_eq_lem_126 (-F'.integrable_integral_eq_of_tendsto_lem)) y = tensorLiouvilleDef_126 F' y
      rw [FilteredRingGrading.convex_measure_eq_lem_1172, hy0]; ring
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 F₀.matrix_linear_eq_lem_3254 c = tensorLiouvilleDef_126 F₀ c := by
      show tensorLiouvilleDef_126 (F₀.convex_measure_eq_lem_126 (-F₀.integrable_integral_eq_of_tendsto_lem)) c = tensorLiouvilleDef_126 F₀ c
      rw [FilteredRingGrading.convex_measure_eq_lem_1172, hc0]; ring
    rw [e1, hz₂, h_mem_hyp_3636, hN.2.1, e2, matrix_linear_eq_lem_9940]; ring
  have h5 : tensorLiouvilleDef_126 F' y + tensorLiouvilleDef_126 F₀ y ≤ tensorLiouvilleDef_126 z₂ y := by
    have e := CoreArithmeticNs3666.convex_measure_le_lem_3684 y F' F₀
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 y F', CoreArithmeticNs3666.convex_measure_eq_lem_500 y F₀, CoreArithmeticNs3666.convex_measure_eq_lem_500 y] at e
    exact e
  have core_arithmetic_eq_lem_23628 : tensorLiouvilleDef_126 F₀ y = 0 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) hind.symm h_step_hyp_49872).2
  have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 z₂ x y
  have h3 : tensorLiouvilleDef_126 z₂ (x ⊞₂ y) ≤ tensorLiouvilleDef_126 z₂ (c ⊞₂ y) + norm_integral_eq_of_measurable_lem z₂ * ε := by
    have e := CoreArithmeticNs3666.abs_le_lem_896 z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (convex_measure_eq_zero_lem_728 z₂)
    linarith [le_abs_self (tensorLiouvilleDef_126 z₂ (x ⊞₂ y) - tensorLiouvilleDef_126 z₂ (c ⊞₂ y))]
  have h_eq_hyp_8490 : tensorLiouvilleDef_126 F₁ x ≤ tensorLiouvilleDef_126 z₂ x + norm_integral_eq_of_measurable_lem x * (K * (δ₁ + 4) + 10 * K) := by
    have e := CoreArithmeticNs3666.abs_le_lem_896 x F₁ z₂
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 x F₁, CoreArithmeticNs3666.convex_measure_eq_lem_500 x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (convex_measure_eq_zero_lem_728 x)
    linarith [le_abs_self (tensorLiouvilleDef_126 F₁ x - tensorLiouvilleDef_126 z₂ x)]
  have h7 : tensorLiouvilleDef_126 F₀ c ≤ tensorLiouvilleDef_126 F c + norm_integral_eq_of_measurable_lem c * (K * (δ₀ + 2)) := by
    have e := CoreArithmeticNs3666.abs_le_lem_896 c F₀ F
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 c F₀, CoreArithmeticNs3666.convex_measure_eq_lem_500 c F] at e
    have e' := mul_le_mul_of_nonneg_left h_step_hyp_2356 (convex_measure_eq_zero_lem_728 c)
    linarith [le_abs_self (tensorLiouvilleDef_126 F₀ c - tensorLiouvilleDef_126 F c)]
  have h_dvd_hyp_98 : norm_integral_eq_of_measurable_lem z₂ ≤ norm_integral_eq_of_measurable_lem F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := Chain2.combinatorics_graph_le_lem_1850 z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_right h_dvd_hyp_98 hε0
  linarith

theorem sum_le_lem_100 {A : MatrixLinearNs110} {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := by
  let D' : ConvexMeasureNs2026.Data2 A.M k :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => MatrixLinearNs370.ConvexMeasureNs2096.convex_measure_iff_lem_104 }
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = 0 := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D']
  have hm : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have h_mem_hyp_3636 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ≤ 0 := by
    have h := WittSubspaceNs838.matrix_linear_le_lem_668 (D'.convex_measure_eq_lem_882 hp)
    rwa [h_eq_hyp_1778, Nat.cast_zero] at h
  have h_eq_hyp_8354 : (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [D'.sum_eq_lem_2154 hp]
    simp [D', FilteredRingGrading.convex_measure_eq_zero_lem_854]
  have hsq := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) = 0 := by
    have hc0 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = 0 := le_antisymm h_mem_hyp_3636 (convex_measure_eq_zero_lem_728 _)
    rw [hc0, h_eq_hyp_8354] at hsq
    have h2 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := ConvexMeasureNs2026.sum_le_lem_754 D D' rfl p hp
  calc norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) + norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) := MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_le_lem_3882 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_integral_eq_of_measurable_lem (D.z v) := rfl

theorem combinatorics_graph_le_lem_520 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (a b : w.A.M.F) : norm_integral_eq_of_measurable_lem (a ⊞₂ b) ≤ norm_integral_eq_of_measurable_lem a + norm_integral_eq_of_measurable_lem b := by
  have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 a b 0 0
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
  exact h

theorem convex_measure_le_lem_3794 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (x c y : w.A.M.F) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : norm_integral_eq_of_measurable_lem x = dist y (x ⊞₂ y) := by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 x y, CoreArithmeticNs3666.convex_measure_le_lem_3588]
  have h2 : norm_integral_eq_of_measurable_lem c = dist y (c ⊞₂ y) := by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 c y, CoreArithmeticNs3666.convex_measure_le_lem_3588]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem convex_measure_le_lem_3148 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {x p : w.A.M.F} {A : ℕ} (hp : ConvexMeasureExactNs p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) x ≤ 2 * e + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have h1 : dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (x.convex_measure_le_lem_8 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : ConvexMeasureExactNs p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.convex_measure_le_lem_8 (A : ℝ≥0) = p := ConvexMeasureExactNs.convex_measure_le_lem_2782 hp'
  have h2 : dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) p = dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) (p.convex_measure_le_lem_8 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (A : ℝ≥0)).dist_le_mul x p
  have h3 := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) (x.convex_measure_le_lem_8 (A : ℝ≥0)) p
  have h4 := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) p x
  rw [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) (x.convex_measure_le_lem_8 _)] at h3
  rw [dist_comm p x] at h4
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1612
