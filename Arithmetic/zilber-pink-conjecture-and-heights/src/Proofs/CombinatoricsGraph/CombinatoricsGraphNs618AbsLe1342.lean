module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs884

theorem abs_le_lem_1342 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) (y : FilteredRingGrading 𝔏) {n n' : v.T.toConvexMeasureNs1682.X}
    (hn : v.convex_measure_eq_lem_7024 n = 0) (hn' : v.convex_measure_eq_lem_7024 n' = 0) : |v.b y n - v.b y n'| ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.convex_measure_eq_lem_1024 0 0 y m
    simpa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using this
  have h := (v.abs_eq_zero_lem_218 y 0).2.2.2.2 n n' hn hn'
  simpa [h0, FilteredRingGrading.convex_measure_eq_zero_lem_720, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] using h

theorem abs_le_lem_664 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) (y y' : FilteredRingGrading 𝔏) {n : v.T.toConvexMeasureNs1682.X}
    (hn : v.convex_measure_eq_lem_7024 n = 0) : |v.b y n - v.b y' n| ≤ dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 * dist n Chain2.o := by
  have h := (v.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn v.convex_measure_eq_zero_lem_570
  simpa [v.convex_measure_eq_zero_lem_268] using h

theorem log_card_le_lem_258 {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := log_card_ne_lem_2 IsConvexMeasureExistsPred82 c₀
  have hp0 : 0 ≤ card_abs_prod_le_lem (fun ω => Z ω ≠ c₀) := by unfold card_abs_prod_le_lem; positivity
  have hp1 := CombinatoricsGraphNs104.convex_measure_le_lem_142 (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := card_abs_prod_le_lem fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end CoreArithmeticNs884

theorem artin_galois_prop_of_log_card_lem_32 (w : CombinatoricsGraphNs232) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : towerBound → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : convexMeasureDef_312) (pB mvpolyPolyIdealDef_20 J₀ : w.A.M.F) (β : ℝ≥0) {T τ h_le_hyp_6258 h_step_hyp_20110 K : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (matrix_eq_zero_lem_168 : (β : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) J₀ - K ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) (β • pB))
    (h_eq_hyp_6070 : dist ((w.A.pl ℓ).nu_2 (β • pB)) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ h_le_hyp_6258)
    (hshift : dist ((w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ h_step_hyp_20110) :
    (β : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) J₀ - (K + √T * (h_le_hyp_6258 + h_step_hyp_20110) + 2 * coreArithmeticDef_620 τ T * (β * norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20)) ≤
      (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y') ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_eq_hyp_8354 : ∀ {Z : towerBound → Γ}, Loc Z → (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).integrable_integral_eq_of_tendsto_lem = 0 := fun IsConvexMeasureExistsPred82 => (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have h_step_hyp_16176 : ∀ {Z : towerBound → Γ}, Loc Z → norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).matrix_linear_eq_lem_3254 ≤ √T := by
    intro Z IsConvexMeasureExistsPred82
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z).matrix_linear_eq_lem_3254 ^ 2 = H Z := by rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm, h_eq_hyp_8354 IsConvexMeasureExistsPred82, convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]; ring
    have h2 := CoreArithmeticNs884.log_card_le_lem_258 IsConvexMeasureExistsPred82
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ h_le_hyp_6258 := le_trans dist_nonneg h_eq_hyp_6070
  have hS : 0 ≤ h_step_hyp_20110 := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).convex_measure_eq_lem_7024 ((w.A.pl ℓ).nu_2 (β • pB)) = 0 := ((w.A.pl ℓ).abs_eq_zero_lem_218 (β • pB) 0).2.1
  have matrix_linear_eq_lem_4296 : (w.A.pl ℓ).convex_measure_eq_lem_7024 ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) = 0 := ((w.A.pl ℓ).abs_eq_zero_lem_218 (β • mvpolyPolyIdealDef_20) 0).2.1
  have h_log_le_hyp_782 : (w.A.pl ℓ).convex_measure_eq_lem_7024 ((w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) = 0 := ((w.A.pl ℓ).abs_eq_zero_lem_218 (β • (γ • mvpolyPolyIdealDef_20)) 0).2.1
  have s2 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) (β • pB) ≤ (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • pB)) := by
    have h := ((w.A.pl ℓ).convex_measure_eq_zero_lem_526 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) (β • pB)).1
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, h_eq_hyp_8354 hV, zero_mul, sub_zero] at h
    exact h
  have witt_subspace_eq_lem_2272 : (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • pB)) ≤ (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) + √T * h_le_hyp_6258 := by
    have h := CoreArithmeticNs884.abs_le_lem_1342 (w.A.pl ℓ) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) hv1 matrix_linear_eq_lem_4296
    have h' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V).matrix_linear_eq_lem_3254 * dist ((w.A.pl ℓ).nu_2 (β • pB)) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ √T * h_le_hyp_6258 :=
      mul_le_mul (h_step_hyp_16176 hV) h_eq_hyp_6070 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • pB)) - (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)))]
  have witt_subspace_eq_lem_3180 : (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) = (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) := by
    have e1 := (w.A.convex_measure_eq_lem_3856 ℓ γ (β • mvpolyPolyIdealDef_20) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20))).2
    have e2 : w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 γ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V) := by rw [← w.A.toConvexMeasureNs210.convex_measure_eq_lem_14]; exact convex_measure_eq_lem_5350 γ hV
    have matrix_linear_eq_lem_9940 : γ • ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) = (w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20)) := by
      rw [← (w.A.convex_measure_eq_lem_3856 ℓ γ (β • mvpolyPolyIdealDef_20) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20))).1, w.A.toConvexMeasureNs210.convex_measure_eq_lem_4068, ← w.A.toConvexMeasureNs210.convex_measure_eq_lem_14]
    rw [← e1, e2, matrix_linear_eq_lem_9940]
  have witt_subspace_le_lem_560 : (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) ≤ (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) + √T * h_step_hyp_20110 := by
    have h := CoreArithmeticNs884.abs_le_lem_1342 (w.A.pl ℓ) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) h_log_le_hyp_782 matrix_linear_eq_lem_4296
    have h' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)).matrix_linear_eq_lem_3254 * dist ((w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ √T * h_step_hyp_20110 :=
      mul_le_mul (h_step_hyp_16176 (hV.convex_measure_eq_lem_1760 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • (γ • mvpolyPolyIdealDef_20))) - (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)))]
  have core_arithmetic_eq_lem_5898 : (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) ≤ (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y') ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) + 2 * coreArithmeticDef_620 τ T * (β * norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20) := by
    have h := CoreArithmeticNs884.abs_le_lem_664 (w.A.pl ℓ) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y') matrix_linear_eq_lem_4296
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)).matrix_linear_eq_lem_3254 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y').matrix_linear_eq_lem_3254 ≤ 2 * coreArithmeticDef_620 τ T :=
      le_trans (FilteredRingGrading.abs_le_lem_1176 hm _ _) (convex_measure_le_of_log_card_lem_4 w.A.toConvexMeasureNs210 (hV.convex_measure_eq_lem_1760 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) Chain2.o ≤ β * norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20 := by
      rw [(w.A.pl ℓ).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
      have h1 := FilteredRingGrading.convex_measure_eq_lem_4926 hm mvpolyPolyIdealDef_20
      have h2 : norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem mvpolyPolyIdealDef_20 :=
        (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [h1]; nlinarith [sq_nonneg mvpolyPolyIdealDef_20.integrable_integral_eq_of_tendsto_lem])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * coreArithmeticDef_620 τ T := by unfold coreArithmeticDef_620; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 γ V)) ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)) - (w.A.pl ℓ).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y') ((w.A.pl ℓ).nu_2 (β • mvpolyPolyIdealDef_20)))]
  linarith

namespace CoreArithmeticNs884

theorem artin_galois_eq_lem_9216 (L : CoreArithmeticNs884) (core_arithmetic_le_lem_1142 : 0 < L.n) (j : ℕ) :
    IsConvexMeasureEqPred184 (L.absDef_414 j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.CoreArithmeticNs286 i ω, L.MatrixLinearNs332 i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have IsConvexMeasureExistsPred82 : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [absDef_414, core_arithmetic_iff_lem_206, IsConvexMeasureExistsPred82]
  | succ j ih => simp only [absDef_414, core_arithmetic_iff_lem_206, hX (L.n - (j + 1)) (by omega), ih]

theorem combinatorics_graph_exists_lem_228 (L : CoreArithmeticNs884) (core_arithmetic_le_lem_1142 : 0 < L.n) (x : towerBound) : 0 ≤ L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 x ∧ L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 x = ((((core_arithmetic_iff_lem_206 (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.absDef_414 m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.absDef_414 (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem combinatorics_graph_eq_lem_280 (L : CoreArithmeticNs884) (core_arithmetic_le_lem_1142 : 0 < L.n) (x : towerBound) :
    ((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) x).val : ℤ) = L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 x := by
  obtain ⟨h0, h1⟩ := L.combinatorics_graph_exists_lem_228 core_arithmetic_le_lem_1142 x
  unfold matrixLinearDef_666
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end CoreArithmeticNs884

namespace CoreArithmeticNs884

theorem artin_galois_prop_lem_96 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {Lp : ℕ} (t : TowerConstants g Lp) (L : CoreArithmeticNs884)
    {G₀ e₀ ε₀ : ℝ} (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (MatrixLinearNs1444 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.M k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (core_arithmetic_le_lem_1142 : 0 < L.n) (gc : ℕ → convexMeasureDef_312)
    (coreArithmeticDef_1412 : ℕ → towerBound → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (h_exists_hyp_348 : ∀ j < L.N, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (gc j) (fun ω => L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ core_arithmetic_iff_lem_206 (coreArithmeticDef_1412 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (h_lt_hyp_1520 : ∀ j < L.N, Loc (coreArithmeticDef_1412 j))
    {h_le_hyp_6258 h_step_hyp_20110 κ : ℝ} (hκ : 0 ≤ κ)
    (h_eq_hyp_6070 : dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.coreArithmeticDef_534 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1444))
      ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤ h_le_hyp_6258)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • (gc j • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)))
        ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤ h_step_hyp_20110)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
      (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((MatrixLinearNs1444 (L.n - k) k).Y (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
          (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((MatrixLinearNs1444 L.n 0).Y (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0))) -
        (g.β * (L.n * κ) + √sc.T * (h_le_hyp_6258 + h_step_hyp_20110) +
          2 * coreArithmeticDef_620 (((L.n : ℝ) + 2) / L.u) sc.T * g.β * norm_integral_eq_of_measurable_lem (L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
      (w.A.pl L.q₀).b (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
          (((coreArithmeticDef_1412 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.val_fld_5168.le
  have polynomial_rings_eq_lem_1442 : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) := Loc.convex_measure_eq_lem_7476 L.deriv_norm_eventually_lem.1 (L.artin_galois_eq_lem_9216 core_arithmetic_le_lem_1142 (L.n - 0))
  have hV : Loc (fun ω => (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((coreArithmeticDef_1412 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (h_lt_hyp_1520 j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (gc j) (fun ω => (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((coreArithmeticDef_1412 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (h_exists_hyp_348 j hj)
    intro ω coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    simp only [convex_measure_eq_lem_1760, Function.comp, core_arithmetic_iff_lem_206] at heq ⊢
    have ha := L.combinatorics_graph_eq_lem_280 core_arithmetic_le_lem_1142 ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (coreArithmeticDef_1412 j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have h_log_hyp_492 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast polynomial_rings_eq_lem_1442)
    have h_log_lt_hyp_62 : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have matrix_eq_zero_lem_168 : ((g.β.toNNReal : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
      (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((MatrixLinearNs1444 L.n 0).Y (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0))) - g.β * (L.n * κ) ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
      (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.coreArithmeticDef_534 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1444) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, hβ]
    have hsum := abs_sum_le_lem_160 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
      (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (MatrixLinearNs1444 (L.n - k) k).Y (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 core_arithmetic_le_lem_1142)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
        (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((MatrixLinearNs1444 (L.n - k) k).Y (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)))) (-κ) (fun k hk => by
        obtain ⟨core_arithmetic_exists_lem_758, matrix_linear_eq_lem_14132⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero core_arithmetic_exists_lem_758) (Finset.mem_range.1 matrix_linear_eq_lem_14132))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have h_prod_mem_hyp_4 : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have h_eq_hyp_1326 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
        (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((MatrixLinearNs1444 L.n 0).Y (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0))) - L.n * κ ≤
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
        (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.coreArithmeticDef_534 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1444) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left h_eq_hyp_1326 g.val_fld_5168.le
    linarith
  have key := artin_galois_prop_of_log_card_lem_32 w L.q₀ hV hY (gc j) (L.coreArithmeticDef_534 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1444)
    (L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) ((MatrixLinearNs1444 L.n 0).Y (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0))) g.β.toNNReal hτ hu
    h_log_hyp_492 matrix_eq_zero_lem_168 h_eq_hyp_6070 (hshift j hj)
  rw [hβ] at key
  linarith

end CoreArithmeticNs884
end AnalyticZeroFree
