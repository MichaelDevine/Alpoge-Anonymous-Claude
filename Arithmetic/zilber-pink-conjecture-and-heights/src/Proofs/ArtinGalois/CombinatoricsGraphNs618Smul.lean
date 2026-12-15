module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem CombinatoricsGraphNs232.ConvexMeasureNs14.smul {x : w.W.M.F} {R B e : ℝ} (h : w.ConvexMeasureNs14 x R B e) (c : ℝ≥0) :
    w.ConvexMeasureNs14 (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul c, ?_⟩
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem CombinatoricsGraphNs232.ConvexMeasureNs14.g {x : w.W.M.F} {R B e : ℝ} (h : w.ConvexMeasureNs14 x R B e) (g : convexMeasureDef_312) : w.ConvexMeasureNs14 (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, CombinatoricsGraphNs232.IsRat.g w hy g, by rw [_root_.dist_smul]; exact hd⟩

theorem artin_galois_prop_lem_1748 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm_integral_eq_of_measurable_lem (w.W.F x) ≤ N) : w.ConvexMeasureNs14 (w.W.F x) (10 * N ^ 2 / e) (w.artinGaloisDef_1328 * (N + 1)) e := by
  set z := w.W.F x
  have h_step_hyp_21172 : z.integrable_integral_eq_of_tendsto_lem = 0 := (w.W.convex_measure_eq_zero_lem_364 hx).1
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by positivity) (CombinatoricsGraphNs232.finrank_card_le_lem_22 w)
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have val_fld_4070 : 0 < N := by linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, h_ne_zero_hyp_1368⟩
  have h_mem_hyp_1580 : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, h_mem_hyp_1580]; positivity
  set u := (z.convex_measure_prop_lem (e / 4) 0 hδ).convex_measure_le_lem_8 a
  obtain ⟨hfin, hD⟩ := w.val_fld_6436.coreArithmeticDef_2316 x (e / 4) 0 hδ a hx
  have h1 : dist u (z.convex_measure_le_lem_8 a) ≤ e / 4 := by
    have hl := (FilteredRingGrading.abs_integral_eq_lem_10 a).dist_le_mul (z.convex_measure_prop_lem (e / 4) 0 hδ) z
    have hr := FilteredRingGrading.convex_measure_le_lem_3330 hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.convex_measure_le_lem_8 a) ≤ dist (z.convex_measure_prop_lem (e / 4) 0 hδ) z := hl
      _ = dist z (z.convex_measure_prop_lem (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.convex_measure_le_lem_8 a) ≤ 4 * e / 7 := by
    have hc := (convex_measure_eq_lem_3174 (W := w.W) hx).convex_measure_le_lem_1708 hn ha0 (k := 2) (by norm_num)
    have core_arithmetic_eq_lem_15176 : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [h_mem_hyp_1580]; field_simp; ring
    rw [core_arithmetic_eq_lem_15176] at hc
    nlinarith [dist_nonneg (x := z) (y := z.convex_measure_le_lem_8 a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.convex_measure_le_lem_8 a) + dist (z.convex_measure_le_lem_8 a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.convex_measure_le_lem_8 a) z]; linarith
  obtain ⟨hc1, norm_le_lem_26⟩ := abs_le_lem_1176 hm u h_step_hyp_21172
  have h_eq_hyp_1590 : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.matrix_linear_eq_lem_3254, (Ext.IsRat.matrix_linear_eq_lem_3254 hfin (convex_measure_eq_lem_1712 a _)).mono ?_ ?_, ?_⟩
  · rw [h_mem_hyp_1580]
    have : |u.integrable_integral_eq_of_tendsto_lem| ≤ e := by linarith
    have h_step_hyp_48100 : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : norm_integral_eq_of_measurable_lem z + e / 4 ≤ N + 1 := by linarith
    exact le_trans hD (mul_le_mul_of_nonneg_left this prop_fld_2202)
  · linarith

theorem artin_galois_prop_lem_1498 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W Z) (10 * N ^ 2 / e) (w.artinGaloisDef_1328 * (N + 1)) e := by
  have hn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ N := by
    have h2 := convex_measure_eq_lem_5852 (W := w.W) IsConvexMeasureExistsPred82
    have h0 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.W Z)
    nlinarith
  exact artin_galois_prop_lem_1748 w (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82) hN he he1 hn

theorem artin_galois_prop_lem_1686 (B : WittSubspaceNs122) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.W) ≤ N) :
    w.ConvexMeasureNs14 (B.mvpoly_poly_eq_lem_14 w.W) (10 * N ^ 2 / e) (w.artinGaloisDef_1328 * (N + 1)) e := by
  have hneg : B.mvpoly_poly_eq_lem_14 w.W = B.g • w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I) := rfl
  have hg : norm_integral_eq_of_measurable_lem (B.g • w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)) = norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)) (0 : w.W.M.F)
    rw [convex_measure_eq_zero_lem_972] at h
    exact h
  have hn' : norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.g w (artin_galois_prop_lem_1748 w (convex_measure_eq_lem_3806 B.I) hN he he1 hn') B.g

theorem artin_galois_eq_lem_2588 (p : CoreArithmeticNs226 L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.primeDef_126 p (coreArithmeticDef_1216 w.W Z t) = coreArithmeticDef_1216 (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := coreArithmeticDef_1216 W Z t
  set μ := coreArithmeticDef_1216 (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : PrimeZmodPrimeStruct p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct p.1.P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have h_step_hyp_45158 : ∀ j, w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (Z j) := fun j =>
    ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 w.toConvexMeasureReductionNs p _ (convex_measure_eq_lem_3392 (hL j))
  have hnr : ∀ y : W.M.F, norm_integral_eq_of_measurable_lem (w.primeDef_126 p y) = norm_integral_eq_of_measurable_lem y := fun y => (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p y).2
  have hζ : norm_integral_eq_of_measurable_lem ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← convex_measure_eq_zero_lem_266]; exact convex_measure_eq_lem_2882 W hKL IsConvexMeasureExistsPred82 hL t t
  have hμ : norm_integral_eq_of_measurable_lem μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← convex_measure_eq_zero_lem_266]; exact convex_measure_eq_lem_2882 (w.A.res p.1.P) hKP IsConvexMeasureExistsPred82 hL t t
  have hj : ∀ j, tensorLiouvilleDef_126 ζ (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) = t j * H (Z j) := by
    intro j
    have h := convex_measure_eq_lem_2882 W hKL IsConvexMeasureExistsPred82 hL t (Pi.single j 1)
    rw [convex_measure_exists_lem_474, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ tensorLiouvilleDef_126 (w.primeDef_126 p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * tensorLiouvilleDef_126 ζ (IsMvpolyPolyIdealEqZeroPred12 W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * tensorLiouvilleDef_126 (w.primeDef_126 p ζ) (w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 W (Z j))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (CoreArithmeticNs2216.convex_measure_le_lem_922 (w.res p) _ _) (t j).coe_nonneg
      _ = ∑ j, tensorLiouvilleDef_126 (w.primeDef_126 p ζ) (t j • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_step_hyp_45158 j, convex_measure_eq_lem_5064]
      _ ≤ tensorLiouvilleDef_126 (w.primeDef_126 p ζ) μ := abs_sum_le_lem_160 _ _ _
  have hd : dist (w.primeDef_126 p ζ) μ ^ 2 ≤ 0 := by
    rw [CoreArithmeticNs3666.abs_le_lem_16, hnr, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.primeDef_126 p ζ) (y := μ)])

end AnalyticZeroFree.Field.Quantitative
