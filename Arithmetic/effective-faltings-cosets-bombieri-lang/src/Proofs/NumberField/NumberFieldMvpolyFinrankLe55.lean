import Proofs.NumberField.NumberFieldPlaceMvpoly19

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs1059

theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

theorem aux_le_lem_9737 (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ auxDef_4765 d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold auxDef_4765
  omega

theorem aux_le_lem_2929 (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      auxDef_4765 d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have aux_sym_1247 : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have aux_sym_2187 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ auxDef_4765 d q r := by
    exact_mod_cast aux_le_lem_9737 d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have h_step_12493 : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left aux_sym_1247 hq
  have aux_sym_7858 : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have aux_sym_755 : (1 : ℝ) * B ≤ auxDef_4765 d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have aux_sym_6595 : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ auxDef_4765 d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end AuxNs1059

open AuxNs1059 in
theorem aux_lem_4451 : AuxNs1059 := by
  intro h_step_15060 h_step_52281 F _ _ q r G B a b R hq hr hB hR _
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast aux_sym_1538
  have hL := aux_le_lem_4573 F
  have hy := hR.aux_sym_6685
  obtain ⟨aux_sym_6804, h_step_41110⟩ := (h_step_52281 F (R.aux_sym_42 G) 0).2.2.2.2.2.1 hy
  have h_step_11388 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_step_7959 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have h_step_31351 : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have aux_sym_1515 := h_step_15060 F q (R.aux_sym_198 G) _ R.num R.den hR.aux_sym_5556 hB' hR.coeff
  have hmax : max (aux_sym_2211 R.num) (aux_sym_2211 R.den) ≤
      aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.finrank_log_fld (by linarith [hR.fld_848])
  have h_step_55426 : (0 : ℝ) ≤ q := by positivity
  have aux_sym_2936 : aux_sym_2211 (R.aux_sym_42 G) ≤ q * aux_sym_4157.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (aux_sym_7133 F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax h_step_55426
    have aux_sym_6589 : aux_sym_2211 (R.aux_sym_42 G) ≤ _ := aux_sym_1515
    nlinarith
  have h_step_1806 := aux_le_lem_2929 (finrank ℚ F) q r aux_sym_1538 (aux_sym_7133 F) B hL hB
  have hA : aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F ≤ aux_sym_2211 (R.aux_sym_42 G) := by
    rw [div_le_iff₀ hd]; linarith
  have h_step_54435 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h_step_49484 : (r : ℝ) * aux_sym_7133 F ≤ r * finrank ℚ F * aux_sym_7133 F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast aux_sym_1538
    have : (0 : ℝ) ≤ r * aux_sym_7133 F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (aux_sym_7133 F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ aux_sym_7133 F := by linarith
    positivity
  have h_step_20966 : (0 : ℝ) ≤ r * finrank ℚ F * aux_sym_7133 F := by
    have : 0 ≤ aux_sym_7133 F := by linarith
    positivity
  refine ⟨div_nonneg aux_sym_6804 hd.le, by linarith, ?_, ?_⟩
  · calc aux_sym_2211 R.beta
        ≤ (aux_sym_2211 (R.aux_sym_42 G) - aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F) / r + finrank ℚ F * aux_sym_7133 F := hR.finrank_fld_3
      _ = (aux_sym_2211 (R.aux_sym_42 G) - aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F + r * (finrank ℚ F * aux_sym_7133 F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ h_step_54435.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right h_step_54435).mpr (by linarith)
  · linarith [hR.finrank_fld]

end aux_sym_5167.AuxNs477
