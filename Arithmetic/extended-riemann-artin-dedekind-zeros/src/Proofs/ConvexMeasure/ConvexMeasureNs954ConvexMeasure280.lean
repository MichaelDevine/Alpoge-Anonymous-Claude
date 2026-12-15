module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def convexMeasureDef_280 {Γ : Type} [Fintype Γ] {V : towerBound → Γ} (hV : MatrixLinearNs1134 V) {u : w.A.M.F} (hu : ConvexMeasureConeNs2 V u)
    (hm : u.integrable_integral_eq_of_tendsto_lem = 0) : ConvexMeasureNs1988 w Γ where
  Y := IsConvexMeasureIffPred24 V u
  eqv := (convex_measure_eq_lem_4758 hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj hV hE
    rw [convex_measure_exists_lem_258 hu g, (convex_measure_eq_lem_924 (W := w.A.toConvexMeasureNs210) g u).2]
    exact hm
  fix := fun E hE => (convex_measure_eq_lem_4758 hV hu).1.polynomial_rings_exists_lem hE

theorem convex_measure_le_lem_1474 {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : tensorLiouvilleDef_126 u v ≤ tensorLiouvilleDef_126 s v := by
  by_contra hlt
  push_neg at hlt
  set d := tensorLiouvilleDef_126 u v - tensorLiouvilleDef_126 s v with hd
  have core_arithmetic_exists_lem_828 : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(norm_integral_eq_of_measurable_lem u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have h_lt_hyp_462 : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast h_lt_hyp_462)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at h2
  have h3 : (t : ℝ) * (2 * d) = norm_integral_eq_of_measurable_lem u ^ 2 + 1 := by
    show (norm_integral_eq_of_measurable_lem u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos core_arithmetic_exists_lem_828).ne'
  have h4 : 0 ≤ norm_integral_eq_of_measurable_lem s ^ 2 := sq_nonneg _
  nlinarith

theorem convex_measure_eq_of_zmod_lem_62 {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o))
    {y₀ : ConvexMeasureNs1988 w (ZMod q × ZMod q')} {y : ConvexMeasureNs1988 w (ZMod q)} {primeDef_66 : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) primeDef_66 ≤ ε)
    (hy : ∀ v : w.A.M.F, ConvexMeasureConeNs2 Z v → v.integrable_integral_eq_of_tendsto_lem = 0 → tensorLiouvilleDef_126 primeDef_66 v ≤ tensorLiouvilleDef_126 (y.Y Z) v + ε' * norm_integral_eq_of_measurable_lem v)
    (hxl : norm_integral_eq_of_measurable_lem (y.Y Z) ^ 2 - δ ≤ tensorLiouvilleDef_126 (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (absDef_484 Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * norm_integral_eq_of_measurable_lem (absDef_484 Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : towerBound → ZMod q × ZMod q' := fun o => (Z o, X' o) with h_step_hyp_56340
  have hV : MatrixLinearNs1134 V := h_eq_hyp_4346
  have hp3 := convex_measure_iff_lem_102.mp (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X') from h_eq_hyp_4346)
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with h_step_hyp_6264
  set m := absDef_484 Z x with h_step_hyp_22828
  set l := y.Y Z with h_step_hyp_316
  have hx0 : x.integrable_integral_eq_of_tendsto_lem = 0 := y₀.mean V hV
  have hp := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 x
  have h_mem_hyp_2948 : ConvexMeasureConeNs2 Z m := hp.1
  have hm0 : m.integrable_integral_eq_of_tendsto_lem = 0 := CoreArithmeticNs24.core_arithmetic_eq_zero_lem_502 (W := w.A.toConvexMeasureNs210) Z hx0
  have h_zmod_ne_zero_hyp_6 : ConvexMeasureConeNs2 Z l := y.fix Z IsConvexMeasureExistsPred82
  have hxm : tensorLiouvilleDef_126 x m = norm_integral_eq_of_measurable_lem m ^ 2 := hp.2.1
  have h_le_hyp_11466 : tensorLiouvilleDef_126 x l ≤ tensorLiouvilleDef_126 m l := hp.2.2.1 l h_zmod_ne_zero_hyp_6
  have h_supp_subset_hyp_12 : ConvexMeasureConeNs2 V m := h_mem_hyp_2948.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, ConvexMeasureConeNs2 V (t • m) := fun t => (closed_abs_eq_lem_2 V).1.smul t _ h_supp_subset_hyp_12
  have htm : ∀ t : ℝ≥0, (t • m).integrable_integral_eq_of_tendsto_lem = 0 := fun t => by rw [FilteredRingGrading.integral_le_lem_12, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have h_tendsto_hyp_104 : ∀ t : ℝ≥0, (convexMeasureDef_280 hV (htV t) (htm t)).Y V = t • m := fun t =>
    (convex_measure_eq_lem_4758 hV (htV t)).2
  have h_step_hyp_39854 : ∀ t : ℝ≥0, (ideal_exists_lem 2 Prod.fst Prod.snd (convexMeasureDef_280 hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (convex_measure_eq_of_inj_lem_46 2 hinj (convexMeasureDef_280 hV (htV t) (htm t)) V hV hI
      ((closed_abs_eq_lem_2 Z).1.smul t _ h_mem_hyp_2948) ((closed_abs_eq_lem_2 X').1.zero) (htm t) convex_measure_eq_zero_lem_180 ?_).trans (h_tendsto_hyp_104 t)
    rw [h_tendsto_hyp_104 t, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  have h_step_hyp_61588 : ∀ t : ℝ≥0, dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V)
        ((ideal_exists_lem 2 Prod.fst Prod.snd (convexMeasureDef_280 hV (htV t) (htm t))).Y V) ≤
        dist x ((convexMeasureDef_280 hV (htV t) (htm t)).Y V) := by
      show dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 ((convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst y₀)).Y V))
        (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 ((convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst (convexMeasureDef_280 hV (htV t) (htm t)))).Y V)) ≤ _
      refine (convex_measure_le_lem_2350 (((convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst y₀)).fix V hV).convex_measure_eq_lem_7594 hV.1)
        (((convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst (convexMeasureDef_280 hV (htV t) (htm t)))).fix V hV).convex_measure_eq_lem_7594 hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((convexMeasureDef_280 hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [h_step_hyp_39854 t, h_tendsto_hyp_104 t] at key
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : tensorLiouvilleDef_126 x m ≤ tensorLiouvilleDef_126 ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) m :=
    convex_measure_le_lem_1474 (fun t _ => h_step_hyp_61588 t)
  have hlip : tensorLiouvilleDef_126 m ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) - tensorLiouvilleDef_126 m primeDef_66 ≤
      norm_integral_eq_of_measurable_lem m * dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) primeDef_66 := CoreArithmeticNs3666.convex_measure_le_lem_66 _ _ _
  have h_eq_hyp_7488 : norm_integral_eq_of_measurable_lem m * dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) primeDef_66 ≤ norm_integral_eq_of_measurable_lem m * ε :=
    mul_le_mul_of_nonneg_left hmid (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 m)
  have h_step_hyp_10622 : tensorLiouvilleDef_126 primeDef_66 m ≤ tensorLiouvilleDef_126 l m + ε' * norm_integral_eq_of_measurable_lem m := hy m h_mem_hyp_2948 hm0
  have hd := CoreArithmeticNs3666.abs_le_lem_16 m l
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 m ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V), CoreArithmeticNs3666.convex_measure_eq_lem_500 m primeDef_66] at hlip
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 l m] at h_step_hyp_10622
  nlinarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
