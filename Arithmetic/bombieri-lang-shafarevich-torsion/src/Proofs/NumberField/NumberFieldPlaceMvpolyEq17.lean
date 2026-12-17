import Proofs.NumberField.NumberFieldPlaceMvpoly19
import Proofs.NumberField.NumberFieldPlaceFinrankLe21
import Proofs.NumberField.NumberFieldFinrankRingHomLe

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs4149

theorem coeff_finsupp_eq_of_mvpoly_lem_34 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : auxDef_426 G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [auxDef_426, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm aux_sym_8036
    have aux_sym_8921 : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply aux_sym_8036
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem log_le_lem_803 (s : ℤ) : Real.log |(s : ℝ)| ≤ aux_sym_17 s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [aux_sym_17]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [aux_sym_17, max_eq_right this]

theorem log_eq_lem_35 {s : ℤ} (hs : s ≠ 0) : aux_sym_17 s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [aux_sym_17, max_eq_right this]

theorem aux_le_lem_1363 (d q r : ℕ) : ∃ P M : ℝ,
    (auxDef_4765 d q r : ℝ) = P + M + auxDef_12330 d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have aux_sym_10106 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
  have h_step_21241 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have h_step_256 : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have h_step_42554 : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have h_step_11541 : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h_step_25930 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have h_step_45546 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have h_step_9877 : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, h_step_25930, ?_, ?_,
    ?_⟩
  · unfold auxDef_4765
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_step_45546 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_step_9877 hd]

end AuxNs4149

open AuxNs4149 in
theorem aux_lem_1254 : AuxNs4149 := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, h_step_25930, aux_sym_7333, hM1, h_step_35330⟩ := aux_le_lem_1363 (finrank ℚ F) q r
  have hL : 1 ≤ aux_sym_7133 F := aux_le_lem_1355
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ auxDef_12330 (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have aux_sym_5980 : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg aux_sym_2439 hn.le
  have h_step_54457 : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have h_step_40507 : (0 : ℝ) ≤ finrank ℚ F * aux_sym_7133 F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have h_step_28529 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have h_step_31351 : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have h_step_7959 : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left h_step_28529 aux_sym_2439
    linarith
  have h_step_30259 : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (auxDef_4765 (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) =
      P * aux_sym_7133 F + M * aux_sym_7133 F + auxDef_12330 (finrank ℚ F) * aux_sym_7133 F + (auxDef_4765 (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * aux_sym_7133 F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * aux_sym_7133 F ≤ M * aux_sym_7133 F := mul_le_mul_of_nonneg_right aux_sym_7333 (by linarith)
  have aux_sym_1008 : (finrank ℚ F : ℝ) * r * aux_sym_7133 F ≤ M * aux_sym_7133 F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have aux_sym_8447 : (finrank ℚ F : ℝ) * r ^ 4 * aux_sym_7133 F ≤ M * aux_sym_7133 F := mul_le_mul_of_nonneg_right h_step_35330 (by linarith)
  have h_step_53809 : 0 ≤ (auxDef_12330 (finrank ℚ F) : ℝ) * aux_sym_7133 F := mul_nonneg hbc (by linarith)
  have aux_sym_6924 : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * aux_sym_7133 F := le_mul_of_one_le_right hn.le hL
  have h_step_3095 : (finrank ℚ F + q + 1 + 1 : ℝ) * aux_sym_7133 F ≤ P * aux_sym_7133 F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have aux_sym_8976 : (finrank ℚ F : ℝ) * aux_sym_7133 F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.place_finrank_fld (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.aux_sym_794 hR.fld_798.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [log_eq_lem_35 hR.fld_798.1]
    have := mul_le_mul_of_nonneg_left hR.aux_sym_9106 hr0
    linarith
  ·
    have := hR.finrank_log_fld_2
    rw [log_eq_lem_35 hR.fld_798.2.1]
    linarith
  ·
    have h1 := hR.log_fld_6
    have h2 := hR.finrank_ideal_fld
    rw [log_eq_lem_35 hR.fld_798.2.2.1]
    linarith
  ·
    have h1 := (aux_lem_7820 F (auxDef_426 (R.aux_sym_198 G) 0 1) R.aux_sym_1869).1
    have h2 : aux_sym_2211 (auxDef_426 (R.aux_sym_198 G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [coeff_finsupp_eq_of_mvpoly_lem_34 hR.aux_sym_5556]
      exact hR.coeff _
    have h3 := hR.fld_703
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold AuxNs5792.aux_decl_251
    linarith
  ·
    have := hR.finrank_log_fld
    linarith
  ·
    have := hR.fld_848
    linarith
  ·
    have hsum := place_log_eq_lem_5 R.num hnum
    have h_step_5457 := place_finrank_eq_lem_11 (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (aux_sym_4157.ht ((a : F) / b) - finrank ℚ F * aux_sym_7133 F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.place_finrank_fld w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_step_5457, hsum] at hle
    have h2 := log_le_lem_803 (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (aux_sym_4157.ht ((a : F) / b) - auxDef_4765 (finrank ℚ F) q r * (aux_sym_7133 F + B)) ≤
        (finrank ℚ F : ℝ) * (aux_sym_4157.ht ((a : F) / b) - finrank ℚ F * aux_sym_7133 F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold aux_sym_4393 at hle
    linarith

end aux_sym_5167.AuxNs477
