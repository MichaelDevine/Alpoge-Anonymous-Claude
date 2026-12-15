import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank
import Proofs.WittSubspace.FAuxLogLe1634
import Proofs.CombinatoricsGraph.FNormLe1184

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace WittSubspaceNs706

theorem coeff_eq_of_mvpoly_poly_lem_312 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : coeffSumDef_4 G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [coeffSumDef_4, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm coeff_ne_zero_of_val_lem
    have IsPolyCoeffNatDegLePred6 : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem log_abs_ne_zero_lem_10 (s : ℤ) : Real.log |(s : ℝ)| ≤ artinGaloisDef s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [artinGaloisDef]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [artinGaloisDef, max_eq_right this]

theorem log_abs_le_lem_58 {s : ℤ} (hs : s ≠ 0) : artinGaloisDef s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [artinGaloisDef, max_eq_right this]

theorem witt_subspace_le_lem_162 (d q r : ℕ) : ∃ P M : ℝ,
    (wittSubspaceDef_410 d q r : ℝ) = P + M + abelianHeightsDef_740 d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have core_arithmetic_eq_lem_23628 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
  have h_dvd_hyp_98 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have h_eq_hyp_32 : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have h_step_hyp_48100 : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have h_step_hyp_13094 : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h_step_hyp_29356 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have h_step_hyp_51420 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have h_le_hyp_2672 : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, h_step_hyp_29356, ?_, ?_,
    ?_⟩
  · unfold wittSubspaceDef_410
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_51420 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2672 hd]

end WittSubspaceNs706

open WittSubspaceNs706 in
theorem witt_subspace_eq_lem_108 : WittSubspaceNs706 := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, h_step_hyp_29356, prop_fld_1538, hM1, h_le_hyp_9894⟩ := witt_subspace_le_lem_162 (finrank ℚ F) q r
  have hL : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_4
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ abelianHeightsDef_740 (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have matrix_linear_lt_lem_254 : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg polynomial_rings_eq_lem_1442 hn.le
  have h_le_hyp_14994 : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have h_finrank_le_hyp_120 : (0 : ℝ) ≤ finrank ℚ F * discrLogAbsDef_6 F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have h_log_hyp_286 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have h_card_le_hyp_258 : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have h_log_hyp_70 : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left h_log_hyp_286 polynomial_rings_eq_lem_1442
    linarith
  have h_eq_hyp_5226 : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) =
      P * discrLogAbsDef_6 F + M * discrLogAbsDef_6 F + abelianHeightsDef_740 (finrank ℚ F) * discrLogAbsDef_6 F + (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * discrLogAbsDef_6 F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * discrLogAbsDef_6 F ≤ M * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right prop_fld_1538 (by linarith)
  have val_fld_388 : (finrank ℚ F : ℝ) * r * discrLogAbsDef_6 F ≤ M * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have val_fld_5166 : (finrank ℚ F : ℝ) * r ^ 4 * discrLogAbsDef_6 F ≤ M * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right h_le_hyp_9894 (by linarith)
  have h_le_hyp_14830 : 0 ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) * discrLogAbsDef_6 F := mul_nonneg hbc (by linarith)
  have prop_fld_1452 : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * discrLogAbsDef_6 F := le_mul_of_one_le_right hn.le hL
  have h_finrank_le_hyp_8 : (finrank ℚ F + q + 1 + 1 : ℝ) * discrLogAbsDef_6 F ≤ P * discrLogAbsDef_6 F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (finrank ℚ F : ℝ) * discrLogAbsDef_6 F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.inf_place_finrank_fld (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.witt_subspace_ne_zero_lem_16 hR.val_fld_1806.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [log_abs_le_lem_58 hR.val_fld_1806.1]
    have := mul_le_mul_of_nonneg_left hR.core_arithmetic_eq_lem_21184 hr0
    linarith
  ·
    have := hR.finrank_log_le_fld_2
    rw [log_abs_le_lem_58 hR.val_fld_1806.2.1]
    linarith
  ·
    have h1 := hR.log_abs_le_fld
    have h2 := hR.ideal_norm_ideal_le_fld
    rw [log_abs_le_lem_58 hR.val_fld_1806.2.2.1]
    linarith
  ·
    have h1 := (combinatorics_graph_eq_lem_1352 F (coeffSumDef_4 (R.sum_eq_lem_32 G) 0 1) R.sumDef_122).1
    have h2 : logHeightFinrankDef_2 (coeffSumDef_4 (R.sum_eq_lem_32 G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [coeff_eq_of_mvpoly_poly_lem_312 hR.IsMvpolyPolySuppLePred16]
      exact hR.coeff _
    have h3 := hR.prop_fld_508
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold WittSubspaceNs1016.mvpolyPolyDef_34
    linarith
  ·
    have := hR.finrank_log_le_fld
    linarith
  ·
    have := hR.prop_fld_634
    linarith
  ·
    have hsum := inf_place_log_eq_of_sum_lem_2 R.num hnum
    have h_step_hyp_6248 := inf_place_finrank_le_of_sum_lem_2 (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((a : F) / b) - finrank ℚ F * discrLogAbsDef_6 F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.inf_place_finrank_fld w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, h_step_hyp_6248, hsum] at hle
    have h2 := log_abs_ne_zero_lem_10 (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (AbcStatement.ht ((a : F) / b) - wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B)) ≤
        (finrank ℚ F : ℝ) * (AbcStatement.ht ((a : F) / b) - finrank ℚ F * discrLogAbsDef_6 F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold logNorm at hle
    linarith

end Arithmetic2.WittSubspaceNs82
