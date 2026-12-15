module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumEq706
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

namespace CoreArithmeticNs1798

theorem convex_measure_eq_lem_7396 (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem convex_measure_eq_lem_7328 (ha : ConvexMeasureNs1910 n a) (i : ℕ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (convex_measure_subset_lem_40 (p := p)).1.1
  refine ⟨(hm i).indicator h_step_hyp_47430, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem convex_measure_le_lem_4170 (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S n a) E) ≤ norm_integral_eq_of_measurable_lem (primeZmodDef_20 S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : towerBound → ZMod (p ^ 0)), primeZmodDef_20 S 0 c L = 0 := by
      intro c L
      simp [primeZmodDef_20, core_arithmetic_prop_lem_1546]
    unfold MatrixLinearNs370.exp_le_of_measurable_lem
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_lem_2438, ConvexMeasureNs1308.convex_measure_eq_lem_4636 (fun g _ => convex_measure_eq_zero_lem_972 g), CoreArithmeticNs3666.convex_measure_iff_lem_362]
      exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
    · rw [CoreArithmeticNs3666.convex_measure_iff_lem_362]
      exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨artinGaloisDef_162, h_le_hyp_686, h_step_hyp_53932⟩ := core_arithmetic_eq_lem_20714 hE
    have mvpoly_poly_ideal_exists_lem_42 := ConvexMeasureNs344.IsAbsPropPred D t (fun i => convex_measure_eq_lem_7328 ha i) (by have := S.val_fld_5902; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (convex_measure_eq_lem_180 S ha).eqv (fun L hL => convex_measure_eq_lem_6038 S ha hL) h_step_hyp_53932
    rw [h_le_hyp_686] at mvpoly_poly_ideal_exists_lem_42
    have hcap : ((fun _ _ => t) ⊓ fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) = fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, min_comm]
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
    have h_step_hyp_47996 := (convex_measure_eq_lem_6038 S (convex_measure_eq_lem_7396 ha t) hE).schemes_curves_eq_lem_2.2.1
    have hsq : norm_integral_eq_of_measurable_lem (MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S (m + 1) a) E) ^ 2 ≤
        norm_integral_eq_of_measurable_lem (primeZmodDef_20 S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [h_step_hyp_47996]
      have hd := convex_measure_le_lem_3508 (matrixDerivDef_4 W (m + 1) E) (MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S (m + 1) a) E)
        (convexMeasureDef_818 D (m + 1) ((fun _ _ => t) ⊓ fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) E)
      rw [hcap] at mvpoly_poly_ideal_exists_lem_42 hd
      nlinarith [sq_nonneg (convexMeasureDef_746 (matrixDerivDef_4 W (m + 1) E) (MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S (m + 1) a) E)
        (convexMeasureDef_818 D (m + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min (a i μ) t) E))]
    nlinarith [CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S (m + 1) a) E),
      CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (primeZmodDef_20 S (m + 1) (fun i μ => min (a i μ) t) E)]

end CoreArithmeticNs1798

theorem convex_measure_eq_lem_4006 (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S n a) E = primeZmodDef_20 S n (fun i μ => min (a i μ) t) E := by
  have hC := CoreArithmeticNs1798.convex_measure_le_lem_4170 S ha t hE
  have hb : ConvexMeasureNs1910 n fun i μ => min (a i μ) t := CoreArithmeticNs1798.convex_measure_eq_lem_7396 ha t
  obtain ⟨E', h_step_hyp_49948, hind⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) hE.1
  have h_step_hyp_45422 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨hE, h_step_hyp_49948, hind.symm⟩
  set q := primeZmodDef_20 S n fun i μ => min (a i μ) t with hq
  set S' : towerBound → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := primeZmodDef_20 S n a E' ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W S' with hu
  have hm : MatrixLinearNs370.exp_le_of_measurable_lem W t (primeZmodDef_20 S n a) E = absDef_484 E u := convex_measure_eq_lem_2370 (W := W) (convex_measure_eq_lem_180 S ha).eqv t h_step_hyp_45422
  rw [hm] at hC ⊢
  have h_dvd_hyp_110 : ConvexMeasureStruct116 q := convex_measure_eq_lem_180 S hb
  have hbt : ∀ μ ∈ matrix_linear_eq_lem_80 p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have h_eq_hyp_6618 : Le q fun E => t • IsMvpolyPolyIdealEqZeroPred12 W E := convex_measure_eq_lem_1924 S hb hbt
  have h_step_hyp_50400 : Loc S' := by
    obtain ⟨I, hI⟩ := h_step_hyp_45422.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have artin_galois_exists_lem_314 : IsConvexMeasureEqPred184 S' (mvpoly_poly_eq_lem_28 E E') := CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 E E') fun z => z.1 + z.2
  have h_step_hyp_61130 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E') (primeZmodDef_20 S n a E') := ((convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem h_step_hyp_49948).mono (CombinatoricsGraphNs104.inj_eq_lem_156 E E')
  have h_step_hyp_39978 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E') (t • IsMvpolyPolyIdealEqZeroPred12 W S') := ConvexMeasureNs1308.convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (W := W) h_step_hyp_50400).mono artin_galois_exists_lem_314) t
  have h_step_hyp_58598 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E') u := ConvexMeasureNs1308.convex_measure_eq_lem_178 h_step_hyp_61130 h_step_hyp_39978
  have L1 : ConvexMeasureNs250 0 q (mvpoly_poly_eq_lem_28 E E') (fun z => z.1 + z.2) (t • IsMvpolyPolyIdealEqZeroPred12 W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 B) artin_galois_exists_lem_314
    exact (dist_eq_zero.2 (convex_measure_eq_of_zmod_lem_312 S (fun z => z) hb hbt hB hiS)).le
  have h_step_hyp_6674 : ConvexMeasureNs250 0 q (mvpoly_poly_eq_lem_28 E E') (fun z => z.1 + z.2) u := by
    have h := ConvexMeasureNs250.box h_dvd_hyp_110 h_step_hyp_39978 h_step_hyp_61130 L1
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (t • IsMvpolyPolyIdealEqZeroPred12 W S')] at h
  have L2 : ConvexMeasureNs250 0 q (mvpoly_poly_eq_lem_28 E E') (fun z => -z.2) (primeZmodDef_20 S n a E') := by
    intro B hB hi
    have h_step_hyp_50662 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B E') := convex_measure_iff_lem_102.2 ⟨hB, h_step_hyp_49948, hi.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 B) (CombinatoricsGraphNs104.inj_eq_lem_156 E E')⟩
    have h_le_hyp_1628 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B fun ω => -E' ω) := MatrixLinearNs1134.convex_measure_eq_lem_3554 h_step_hyp_50662 (by
      intro ω ω'
      simp [mvpoly_poly_eq_lem_28, Prod.mk.injEq, neg_inj])
    have h1 := submodule_le_lem_94 S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) h_le_hyp_1628
    rw [convex_measure_eq_lem_1510 S ha h_step_hyp_49948] at h1
    exact (dist_eq_zero.2 h1).le
  have IsMvpolyPolySubmoduleEventuallyPred6 : ConvexMeasureNs250 0 q (mvpoly_poly_eq_lem_28 E E') (fun z => -z.2) u := ConvexMeasureNs250.box h_dvd_hyp_110 h_step_hyp_61130 h_step_hyp_39978 L2
  have hshift : ConvexMeasureNs250 0 q (mvpoly_poly_eq_lem_28 E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.wittSubspaceDef_454 hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : towerBound → ZMod (p ^ n) := fun ω => B ω + -E' ω with h_step_hyp_23372
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (h_step_hyp_6674 B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (IsMvpolyPolySubmoduleEventuallyPred6 B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [h_step_hyp_23372]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : norm_integral_eq_of_measurable_lem (q E) ^ 2 - 0 * norm_integral_eq_of_measurable_lem (q E) ≤ tensorLiouvilleDef_126 (q E) u :=
    convex_measure_le_lem_2224 (f := Prod.fst) h_dvd_hyp_110 h_eq_hyp_6618 h_step_hyp_45422.1 hE h_step_hyp_58598 hshift
  have h_step_hyp_59894 : q E ∈ {y : W.M.F | ConvexMeasureConeNs2 E y} := h_dvd_hyp_110.eqv.polynomial_rings_exists_lem hE
  have hB : tensorLiouvilleDef_126 u (q E) ≤ tensorLiouvilleDef_126 (absDef_484 E u) (q E) :=
    (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 E).1 (closed_abs_eq_lem_2 E).2 u).2.2.1 (q E) h_step_hyp_59894
  have hd := CoreArithmeticNs3666.abs_le_lem_16 (absDef_484 E u) (q E)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (q E) u] at hA
  have hsq : dist (absDef_484 E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (absDef_484 E u), CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := absDef_484 E u) (y := q E)])

end AnalyticZeroFree.Cone
