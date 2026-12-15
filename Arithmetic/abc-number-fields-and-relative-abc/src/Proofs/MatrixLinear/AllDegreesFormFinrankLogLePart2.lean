import Proofs.CoreArithmetic.AllDegreesFormMatrixEq1142Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F} (val_fld_4966 : FinrankStruct64 (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit val_fld_4966 in
theorem finrank_log_le_of_matrix_lem_2 (he : IsFinrankLogExpLePred e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, logHeightFinrankDef_2 (g k i) ≤ c) :
    Real.log (matrixMatrixDef_2 (finrankMatrixSumDef e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have coeff_ne_zero_of_val_lem : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (MatrixLinearRegularNs4.log_le_lem_1174 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Plane F) × (ι × Plane F) => (finrankMatrixSumDef e g p.1 p.2).natAbs)
  rw [matrixMatrixDef_2, hp]
  rcases Nat.eq_zero_or_pos (finrankMatrixSumDef e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (finrank_log_le_of_matrix_lem e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (logHeightFinrankDef_2 (g p.1.1 p.2.1)) := by
    rw [logHeightFinrankDef_2, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem finrank_log_le_of_matrix_inj_lem (d : ConvexMeasureNs62 A) (he : IsFinrankLogExpLePred e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.ConvexMeasureNs104 S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, logHeightFinrankDef_2 (g k i) ≤ c) :
    d.deg (wittSubspaceDef_908 val_fld_4966 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + finrankLogDef_16 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (wittSubspaceDef_908 val_fld_4966 e (S.map (matrixLinearDef_18 g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := MatrixLinearRegularNs4.finrank_matrix_lt_lem (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (matrixLinearDef_18 g) : B.M.Sub ι) = S := CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := wittSubspaceDef_908 val_fld_4966 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := core_arithmetic_eq_lem_10778 val_fld_4966 e hS
  have h := d.IsAbsExistsPred156 (finrankMatrixSumDef e g) Y hY (inj_prop_of_matrix_lem_32 e hg)
  rw [← core_arithmetic_eq_of_matrix_lem_550 val_fld_4966 e g S] at h
  have h_eq_hyp_2368 := CoreArithmeticNs3200.matrix_le_lem_216 (finrankMatrixSumDef e g) hY
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 Y ≤ m * (D + D) := by
    refine (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top).trans_eq ?_
    rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (MatrixLinearRegularNs4.log_le_lem_1174 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have h_log_le_hyp_998 : 0 ≤ Real.log (matrixMatrixDef_2 (finrankMatrixSumDef e g)) := Real.log_natCast_nonneg _
  have diff_on_diff_exists_lem_8 := finrank_log_le_of_matrix_lem_2 e he g c hc
  have ideal_iff_lem_88 := MatrixLinearRegularNs4.log_card_le_of_matrix_lem_4 (finrankMatrixSumDef e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at ideal_iff_lem_88
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_le_hyp_15032 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have mvpoly_poly_tot_deg_le_lem_206 : ConvexMeasureNs826.matrixLinearDef_900 Y * Real.log (matrixMatrixDef_2 (finrankMatrixSumDef e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h_le_hyp_6494 : 0 ≤ m * (D + D) := by positivity
  have h_step_hyp_51514 : matrixLogPrimeDef (finrankMatrixSumDef e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    ideal_iff_lem_88.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) h_le_hyp_6494)
  have hr := MatrixLinearRegularNs4.discr_abs_le_lem_26 F
  have hr' : 0 ≤ m * (D + D) * discrFinrankLogDef_4 F := mul_nonneg h_le_hyp_6494 hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold finrankLogDef_16
  nlinarith

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
