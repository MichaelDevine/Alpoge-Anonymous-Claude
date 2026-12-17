import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs1592

theorem eq_of_laurent_subalgebra_lem_2 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : aux_sym_383 A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [aux_sym_383, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem log_sum_lem_10 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem aux_ne_lem_176 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem place_log_of_number_field_lem_7 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (aux_ne_lem_176 hx).subset fun v aux_sym_6589 => ?_
  intro h1
  have h2 := Function.mem_support.mp aux_sym_6589
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem place_log_of_number_field_lem_4 {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (aux_ne_lem_176 hc).subset fun v aux_sym_6589 => ?_
  intro h1
  have h2 := Function.mem_support.mp aux_sym_6589
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end AuxNs1592

theorem AuxNs1592 : auxDef_7803 := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ h_step_23956 h0 h_step_51736 hint hle
  classical
  rw [AuxNs1592.eq_of_laurent_subalgebra_lem_2] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let h_step_48986 : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (h_step_48986 v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases aux_sym_6589 : 1 ≤ v c
    · simp only [h_step_48986, ite_eq_left aux_sym_6589, h_step_51736]
    · simp only [h_step_48986, ite_eq_right aux_sym_6589, h0]
  have aux_sym_4244 : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v aux_sym_6589 hc
    rw [hc, map_zero] at aux_sym_6589
    linarith
  have aux_sym_2202 : ∀ v : FinitePlace F, Real.log (v ((h_step_48986 v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases aux_sym_6589 : 1 ≤ v c
    · have hc := aux_sym_4244 v aux_sym_6589
      rw [ite_eq_left aux_sym_6589, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact aux_sym_6589)]
    · rw [ite_eq_right aux_sym_6589, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp aux_sym_6589).le), add_zero]
  have key := hle η h_step_48986 hη ?_ ?_
  rotate_left
  · intro v
    by_cases aux_sym_6589 : 1 ≤ v c
    · refine ⟨by simpa only [h_step_48986, ite_eq_left aux_sym_6589] using h_step_23956, ?_,
        by simpa only [h_step_48986, ite_eq_left aux_sym_6589] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left aux_sym_6589]
      exact div_ne_zero (mul_ne_zero hR' (aux_sym_4244 v aux_sym_6589)) hb
    · refine ⟨by simpa only [h_step_48986, ite_eq_right aux_sym_6589] using hθ, ?_,
        by simpa only [h_step_48986, ite_eq_right aux_sym_6589] using (hint v).1 (not_le.mp aux_sym_6589)⟩
      rw [hcoeff v, ite_eq_right aux_sym_6589]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (AuxNs1592.aux_ne_lem_176 hRb).subset fun v aux_sym_6589 => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply aux_sym_6589
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((AuxNs1592.aux_ne_lem_176 hRb).union (AuxNs1592.aux_ne_lem_176 hc)).subset
        fun v aux_sym_6589 => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply aux_sym_6589
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((h_step_48986 v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr aux_sym_2202, finsum_add_distrib (AuxNs1592.place_log_of_number_field_lem_7 hRb)
      (AuxNs1592.place_log_of_number_field_lem_4 c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have h_step_9204 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have aux_sym_6589 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => aux_sym_6589 v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_step_45602 := AuxNs1592.log_sum_lem_10 hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, h_step_9204, h_step_45602]

end aux_sym_5167.aux_sym_7962.AuxNs1254
