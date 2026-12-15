import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.WittSubspace.DeductionWittSubspaceInf
import Proofs.WittSubspace.DeductionInfPlaceExp
import Proofs.WittSubspace.DeductionWittSubspaceEqPart4

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma sum_ne_zero_lem_22 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma convex_measure_ne_zero_of_sum_lem {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma convex_measure_ne_zero_of_cont_sum_lem {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (convex_measure_ne_zero_of_sum_lem T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma inf_place_lt_lem_4 : volume (infPlaceDef_4 K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma polynomial_rings_eq_lem_22 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (IsAbsLtPred12 A y * matrixDef_738 A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [IsAbsLtPred12, matrixDef_738]
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [matrixDef_738, hA, ite_false]
    rw [Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by simp)]
    simp

private lemma convex_measure_prop_of_inf_place_cont_lem_2 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (IsAbsLtPred12 A y * matrixDef_738 A a (fun v ↦ t * expInfPlaceDef y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ infPlaceSumInfPlaceDef y v := inf_place_sum_eq_of_cont_lem
  unfold IsAbsLtPred12 matrixDef_738 expInfPlaceDef
  fun_prop

open scoped Classical in
theorem integral_ne_zero_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in infPlaceDef_4 K,
      ‖w b * (IsAbsLtPred12 A y * matrixDef_738 A (b : K) (fun v ↦ t * expInfPlaceDef y v))‖ₑ ≠ ⊤) :
    infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in infPlaceDef_4 K,
        w b * (IsAbsLtPred12 A y * matrixDef_738 A (b : K) (fun v ↦ t * expInfPlaceDef y v)) := by
  have := sum_ne_zero_lem_22 (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (IsAbsLtPred12 A y * matrixDef_738 A a (fun v ↦ t * expInfPlaceDef y v)) with hF
  set μ := volume.restrict (infPlaceDef_4 K) with hμ
  have h_step_hyp_48054 : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : infPlaceDef_20 (S : Set K) w A t = ∫ y in infPlaceDef_4 K, ∑' a : (S : Set K), F a y := by
    unfold infPlaceDef_20
    congr 1
    funext y
    rw [witt_subspace_prop_of_inf_place_sum_lem, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, IsAbsLtPred12]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ polynomial_rings_eq_lem_22 w A y _
  have h_le_hyp_4022 : ∫⁻ y in infPlaceDef_4 K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (inf_place_lt_lem_4 (K := K)).ne)
  have h_eq_hyp_1042 : ∑' a : (S : Set K), ∫⁻ y in infPlaceDef_4 K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [convex_measure_ne_zero_of_cont_sum_lem (S : Set K) h_step_hyp_48054 (fun a ↦ ∫⁻ y in infPlaceDef_4 K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨h_le_hyp_4022, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (convex_measure_prop_of_inf_place_cont_lem_2 w A t a).aestronglyMeasurable) h_eq_hyp_1042]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in infPlaceDef_4 K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal h_eq_hyp_1042) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top h_eq_hyp_1042 (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in infPlaceDef_4 K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in infPlaceDef_4 K, F 0 y = polynomialRingsDef_56 K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, polynomialRingsDef_56]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [convex_measure_ne_zero_of_cont_sum_lem (S : Set K) h_step_hyp_48054 (fun a ↦ ∫ y in infPlaceDef_4 K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end ZetaLSeriesNs44

end Deduction
