import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.Measure.MeasureNumberFieldPlaceEq7
import Proofs.Measure.MeasureNumberFieldPlaceEq4
import Proofs.Measure.MeasureNumberFieldPlaceEq5

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux_lem_6332 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma aux_sym_3473 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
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
private lemma sum_ne_zero_lem {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (aux_sym_3473 T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma measure_lt_lem : volume (aux_sym_1128 K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma aux_sym_44 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (auxDef_3914 A y * aux_sym_8395 A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [auxDef_3914, aux_sym_8395]
  · obtain ⟨v, aux_sym_6589⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [aux_sym_8395, hA, ite_false]
    rw [Finset.prod_eq_zero aux_sym_6589 (by simp)]
    simp

private lemma aux_sym_8851 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (auxDef_3914 A y * aux_sym_8395 A a (fun v ↦ t * aux_sym_9940 y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ aux_sym_10876 y v := aux_sym_8687
  unfold auxDef_3914 aux_sym_8395 aux_sym_9940
  fun_prop

open scoped Classical in
theorem integral_sum_ne_zero_of_place_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in aux_sym_1128 K,
      ‖w b * (auxDef_3914 A y * aux_sym_8395 A (b : K) (fun v ↦ t * aux_sym_9940 y v))‖ₑ ≠ ⊤) :
    aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in aux_sym_1128 K,
        w b * (auxDef_3914 A y * aux_sym_8395 A (b : K) (fun v ↦ t * aux_sym_9940 y v)) := by
  have := aux_lem_6332 (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (auxDef_3914 A y * aux_sym_8395 A a (fun v ↦ t * aux_sym_9940 y v)) with hF
  set μ := volume.restrict (aux_sym_1128 K) with hμ
  have h_step_42514 : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : aux_sym_4454 (S : Set K) w A t = ∫ y in aux_sym_1128 K, ∑' a : (S : Set K), F a y := by
    unfold aux_sym_4454
    congr 1
    funext y
    rw [sum_eq_of_place_complex_lem, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, auxDef_3914]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ aux_sym_44 w A y _
  have h_step_14704 : ∫⁻ y in aux_sym_1128 K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (measure_lt_lem (K := K)).ne)
  have h_step_6095 : ∑' a : (S : Set K), ∫⁻ y in aux_sym_1128 K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [sum_ne_zero_lem (S : Set K) h_step_42514 (fun a ↦ ∫⁻ y in aux_sym_1128 K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨h_step_14704, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (aux_sym_8851 w A t a).aestronglyMeasurable) h_step_6095]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in aux_sym_1128 K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal h_step_6095) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top h_step_6095 (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in aux_sym_1128 K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in aux_sym_1128 K, F 0 y = auxDef_348 K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, auxDef_348]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [sum_ne_zero_lem (S : Set K) h_step_42514 (fun a ↦ ∫ y in aux_sym_1128 K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end aux_sym_9369

end AuxNs288
