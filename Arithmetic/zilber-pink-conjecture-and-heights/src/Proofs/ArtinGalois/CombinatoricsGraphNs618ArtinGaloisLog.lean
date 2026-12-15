module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart21
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsLe1342
import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardExists
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_log_card_lem_32 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : towerBound → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : convexMeasureDef_312) (pB mvpolyPolyIdealDef_20 J₀ : w.W.M.F) (β : ℝ≥0) {T τ h_le_hyp_6258 h_step_hyp_20110 K : ℝ}
    (hτ : card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (matrix_eq_zero_lem_168 : (β : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W V) J₀ - K ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W V) (β • pB))
    (h_eq_hyp_6070 : dist ((w.norm_iff_lem p).nu_2 (β • pB)) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ h_le_hyp_6258)
    (hshift : dist ((w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ h_step_hyp_20110) :
    (β : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W V) J₀ - (K + √T * (h_le_hyp_6258 + h_step_hyp_20110) + 2 * coreArithmeticDef_620 τ T * (β * norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20)) ≤
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W Y') ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) := by
  have hm : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans w.W.mass
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_eq_hyp_8354 : ∀ {Z : towerBound → Γ}, Loc Z → (IsMvpolyPolyIdealEqZeroPred12 w.W Z).integrable_integral_eq_of_tendsto_lem = 0 := fun IsConvexMeasureExistsPred82 => (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have h_step_hyp_16176 : ∀ {Z : towerBound → Γ}, Loc Z → norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z).matrix_linear_eq_lem_3254 ≤ √T := by
    intro Z IsConvexMeasureExistsPred82
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z).matrix_linear_eq_lem_3254 ^ 2 = H Z := by rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm, h_eq_hyp_8354 IsConvexMeasureExistsPred82, convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]; ring
    have h2 := AnalyticZeroFree.CoreArithmeticNs884.log_card_le_lem_258 IsConvexMeasureExistsPred82
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.norm_iff_lem p).convex_measure_eq_lem_7024 ((w.norm_iff_lem p).nu_2 (β • pB)) = 0 := ((w.norm_iff_lem p).abs_eq_zero_lem_218 (β • pB) 0).2.1
  have matrix_linear_eq_lem_4296 : (w.norm_iff_lem p).convex_measure_eq_lem_7024 ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) = 0 := ((w.norm_iff_lem p).abs_eq_zero_lem_218 (β • mvpolyPolyIdealDef_20) 0).2.1
  have h_log_le_hyp_782 : (w.norm_iff_lem p).convex_measure_eq_lem_7024 ((w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) = 0 :=
    ((w.norm_iff_lem p).abs_eq_zero_lem_218 (β • (γ • mvpolyPolyIdealDef_20)) 0).2.1
  have s2 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W V) (β • pB) ≤ (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W V) ((w.norm_iff_lem p).nu_2 (β • pB)) := by
    have h := ((w.norm_iff_lem p).convex_measure_eq_zero_lem_526 (IsMvpolyPolyIdealEqZeroPred12 w.W V) (β • pB)).1
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, h_eq_hyp_8354 hV, zero_mul, sub_zero] at h
    exact h
  have witt_subspace_eq_lem_2272 : (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W V) ((w.norm_iff_lem p).nu_2 (β • pB)) ≤
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W V) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) + √T * h_le_hyp_6258 := by
    have h := AnalyticZeroFree.CoreArithmeticNs884.abs_le_lem_1342 (w.norm_iff_lem p) (IsMvpolyPolyIdealEqZeroPred12 w.W V) hv1 matrix_linear_eq_lem_4296
    have h' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W V).matrix_linear_eq_lem_3254 * dist ((w.norm_iff_lem p).nu_2 (β • pB)) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ √T * h_le_hyp_6258 :=
      mul_le_mul (h_step_hyp_16176 hV) h_eq_hyp_6070 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W V) ((w.norm_iff_lem p).nu_2 (β • pB)) -
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W V) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)))]
  have witt_subspace_eq_lem_3180 : (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W V) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) =
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) := by
    have e2 : w.W.matrix_linear_eq_lem_120 γ (IsMvpolyPolyIdealEqZeroPred12 w.W V) = IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V) := by rw [← ConvexMeasureNs210.convex_measure_eq_lem_14]; exact convex_measure_eq_lem_5350 γ hV
    have matrix_linear_eq_lem_9940 : (w.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 γ ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) = (w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20)) := by
      rw [← w.toConvexMeasureReductionNs.artin_galois_eq_lem_2948 p γ, w.W.convex_measure_eq_lem_4068, ← ConvexMeasureNs210.convex_measure_eq_lem_14]
    rw [← w.toConvexMeasureReductionNs.core_arithmetic_eq_lem_3396 p γ (IsMvpolyPolyIdealEqZeroPred12 w.W V), e2, matrix_linear_eq_lem_9940]
  have witt_subspace_le_lem_560 : (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) ≤
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) + √T * h_step_hyp_20110 := by
    have h := AnalyticZeroFree.CoreArithmeticNs884.abs_le_lem_1342 (w.norm_iff_lem p) (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) h_log_le_hyp_782 matrix_linear_eq_lem_4296
    have h' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)).matrix_linear_eq_lem_3254 * dist ((w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) ≤
        √T * h_step_hyp_20110 := mul_le_mul (h_step_hyp_16176 (hV.convex_measure_eq_lem_1760 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) -
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)))]
  have core_arithmetic_eq_lem_5898 : (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) ≤
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W Y') ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) + 2 * coreArithmeticDef_620 τ T * (β * norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20) := by
    have h := AnalyticZeroFree.CoreArithmeticNs884.abs_le_lem_664 (w.norm_iff_lem p) (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) (IsMvpolyPolyIdealEqZeroPred12 w.W Y') matrix_linear_eq_lem_4296
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)).matrix_linear_eq_lem_3254 (IsMvpolyPolyIdealEqZeroPred12 w.W Y').matrix_linear_eq_lem_3254 ≤ 2 * coreArithmeticDef_620 τ T :=
      le_trans (FilteredRingGrading.abs_le_lem_1176 hm _ _) (convex_measure_le_of_log_card_lem_4 w.W (hV.convex_measure_eq_lem_1760 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) Chain2.o ≤ β * norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20 := by
      rw [(w.norm_iff_lem p).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
      have h1 := FilteredRingGrading.convex_measure_eq_lem_4926 hm mvpolyPolyIdealDef_20
      have h2 : norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20 :=
        (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [h1]; nlinarith [sq_nonneg mvpolyPolyIdealDef_20.integrable_integral_eq_of_tendsto_lem])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * coreArithmeticDef_620 τ T := by unfold coreArithmeticDef_620; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 γ V)) ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)) -
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W Y') ((w.norm_iff_lem p).nu_2 (β • mvpolyPolyIdealDef_20)))]
  have hB : 0 ≤ h_le_hyp_6258 := le_trans dist_nonneg h_eq_hyp_6070
  linarith

end AnalyticZeroFree.Field.Quantitative

namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem artin_galois_eq_lem_9216 (G : CoreArithmeticNs3528 b c) (core_arithmetic_le_lem_1142 : 0 < G.n) (j : ℕ) :
    IsConvexMeasureEqPred184 (G.absDef_414 j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.CoreArithmeticNs286 i o, G.MatrixLinearNs332 i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have IsConvexMeasureExistsPred82 : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [absDef_414, IsConvexMeasureExistsPred82]
  | succ j ih => simp only [absDef_414, hX (G.n - (j + 1)) (by omega), ih]

theorem artin_galois_prop_lem_96 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (p₀ : CoreArithmeticNs226 L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (C : Chain2 g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.M k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (core_arithmetic_le_lem_1142 : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {h_step_hyp_36 : ℝ} (gc : ℕ → convexMeasureDef_312) (coreArithmeticDef_1412 : ℕ → towerBound → convexMeasureDef_696 w.D N₀)
    (h_exists_hyp_348 : ∀ j < G.N, card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 (gc j) (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) o ≠ coreArithmeticDef_1412 j o) ≤ h_step_hyp_36)
    (h_lt_hyp_1520 : ∀ j < G.N, Loc (coreArithmeticDef_1412 j))
    {h_le_hyp_6258 h_step_hyp_20110 κ : ℝ} (hκ : 0 ≤ κ)
    (h_eq_hyp_6070 : dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂
        G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)))
      ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤ h_le_hyp_6258)
    (hshift : ∀ j < G.N,
      dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (gc j • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)))
        ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤ h_step_hyp_20110)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
        ((MatrixLinearNs1444 (G.n - k) k τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : h_step_hyp_36 ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
          (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (h_le_hyp_6258 + h_step_hyp_20110) +
          2 * coreArithmeticDef_620 h_step_hyp_36 sc.T * g.β *
            norm_integral_eq_of_measurable_lem (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
      (w.norm_iff_lem p₀).b (IsMvpolyPolyIdealEqZeroPred12 w.W (coreArithmeticDef_1412 j))
        ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.val_fld_5168.le
  have hloc : Loc (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0) := Loc.convex_measure_eq_lem_7476 G.deriv_norm_eventually_lem.1 (G.artin_galois_eq_lem_9216 core_arithmetic_le_lem_1142 (G.n - 0))
  have hV : Loc (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) := hloc.comp (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀)
  have h_log_hyp_492 : Real.log 2 + Real.log (Fintype.card (convexMeasureDef_696 w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (convexMeasureDef_696 w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [convexMeasureDef_696, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have h_step_hyp_49662 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [ConvexMeasureReductionNs.finrank_card_exists_lem_4 w.toConvexMeasureReductionNs, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, h_step_hyp_49662]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have matrix_eq_zero_lem_168 : ((g.β.toNNReal : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
      (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
        (g.β.toNNReal • (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂
          G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, hβ]
    have h1 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
      (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444) (G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)
    have h2 : ∑ h_step_hyp_13470 ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
          ((MatrixLinearNs1444 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M h_step_hyp_13470.1) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 h_step_hyp_13470.1 o)) ≤
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) (G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444) :=
      abs_sum_le_lem_160 _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun h_step_hyp_13470 => tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
        ((MatrixLinearNs1444 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M h_step_hyp_13470.1) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 h_step_hyp_13470.1 o))) (-κ)
      (fun h_step_hyp_13470 hk => by
        obtain ⟨schemes_curves_mem_lem_272, -⟩ := Finset.mem_product.1 hk
        obtain ⟨matrix_linear_eq_lem_14132, core_arithmetic_exists_lem_758⟩ := Finset.mem_sdiff.1 schemes_curves_mem_lem_272
        exact hpos h_step_hyp_13470.1 (Nat.pos_of_ne_zero (by simpa using core_arithmetic_exists_lem_758)) (Finset.mem_range.1 matrix_linear_eq_lem_14132) h_step_hyp_13470.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 =
        core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o) := rfl
    rw [htop] at h1
    have h_eq_hyp_1326 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
        (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
          ((core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) ⊞₂
            G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left h_eq_hyp_1326 g.val_fld_5168.le
    rw [mul_sub] at this
    linarith
  have key := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_of_log_card_lem_32 w p₀ hV (h_lt_hyp_1520 j hj) (gc j)
    (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂ G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)
    (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)
    (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
    g.β.toNNReal (h_exists_hyp_348 j hj) hu h_log_hyp_492 matrix_eq_zero_lem_168 h_eq_hyp_6070 (hshift j hj)
  rw [hβ] at key
  linarith

end AnalyticZeroFree.Field.CoreArithmeticNs3528
