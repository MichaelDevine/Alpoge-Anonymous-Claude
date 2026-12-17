module
public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open NumberField

private lemma place_log_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, Real.log (w x) =
      -∑ v : InfinitePlace F, v.mult * Real.log (v x) := by
  have hinf (v : InfinitePlace F) : 0 < v x := v.pos_iff.mpr hx
  have hfin (w : FinitePlace F) : 0 < w x := w.pos_iff.mpr hx
  have aux_sym_8200 := prod_abs_eq_one hx
  have h := congrArg Real.log aux_sym_8200
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one aux_sym_8200) (right_ne_zero_of_mul_eq_one aux_sym_8200),
    Real.log_prod fun v _ ↦ (pow_pos (hinf v) _).ne', Real.log_finprod hfin, Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith

theorem aux_lem_18532 : numberFieldPlaceFinrankDef_29 := by
  intro F _ _ U q hU hq
  have hU₀ : (U : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU).ne'
  have hq₀ : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have h_step_5457 : ∑ v : InfinitePlace F, (v.mult : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) =
      Module.finrank ℚ F * (Real.log U - Real.log q) := by
    simp only [map_div₀, InfinitePlace.map_natCast, ← Finset.sum_mul, h_step_5457,
      Real.log_div hU₀ hq₀]
  have hfin : ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F))) =
      Module.finrank ℚ F * Real.log U := by
    simp only [one_div, map_inv₀, Real.log_inv, finsum_neg_distrib,
      place_log_of_number_field_lem_2 (Nat.cast_ne_zero.mpr hU.ne' : (U : F) ≠ 0),
      InfinitePlace.map_natCast, ← Finset.sum_mul, h_step_5457, neg_neg]
  rw [hinf, hfin]
  ring

end aux_sym_5167.aux_sym_3096.AuxNs150
