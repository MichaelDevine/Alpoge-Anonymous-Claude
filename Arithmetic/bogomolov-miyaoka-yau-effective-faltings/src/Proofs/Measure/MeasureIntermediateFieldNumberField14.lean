import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs4734

variable {F : Type} [Field F] [NumberField F]

lemma place_log_lem_6 {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma aux_ne_lem_176 {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma aux_lt_lem_156 (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (aux_sym_6589 : 1 < v a) => ?_
    rw [ha, map_zero] at aux_sym_6589
    exact absurd aux_sym_6589 (by norm_num)
  · exact (aux_ne_lem_176 ha).subset fun v aux_sym_6589 => ne_of_gt aux_sym_6589

lemma log_lem_2 {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have h_step_51284 : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div h_step_51284 hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero h_step_51284 (pow_ne_zero _ hva)) hvb,
      Real.log_mul h_step_51284 (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma aux_lem_200 {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((aux_ne_lem_176 hR').union (aux_ne_lem_176 hb)).union (aux_lt_lem_156 a)).subset ?_
  intro v aux_sym_6589
  simp only [Set.mem_ofPred_eq] at aux_sym_6589
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply aux_sym_6589
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end AuxNs4734

theorem aux_lem_9942 : AuxNs4734 := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨AuxNs4734.aux_lem_200 hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have aux_sym_10836 : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (AuxNs4734.aux_ne_lem_176 hR').subset fun v aux_sym_6589 h1 => aux_sym_6589 (by simp [h1])
  have aux_sym_1795 : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (AuxNs4734.aux_ne_lem_176 hb).subset fun v aux_sym_6589 h1 => aux_sym_6589 (by simp [h1])
  have aux_sym_10768 : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (AuxNs4734.aux_lt_lem_156 a).subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support] at aux_sym_6589
    by_contra h
    apply aux_sym_6589
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [AuxNs4734.log_lem_2 hb hR]
  rw [finsum_sub_distrib (aux_sym_10836.union aux_sym_10768 |>.subset (Function.support_add _ _)) aux_sym_1795,
    finsum_add_distrib aux_sym_10836 aux_sym_10768, ← mul_finsum, AuxNs4734.place_log_lem_6 hR', AuxNs4734.place_log_lem_6 hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end aux_sym_5167.aux_sym_7962.AuxNs1254
