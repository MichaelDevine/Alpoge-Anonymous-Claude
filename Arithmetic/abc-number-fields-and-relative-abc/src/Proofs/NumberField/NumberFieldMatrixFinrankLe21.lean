import Proofs.NumberField.NumberFieldMatrixFinrankEq36

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F} (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B) (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit aux_sym_8134 in
theorem finrank_log_le_of_matrix_lem_2 (he : numberFieldFinrankExpDef_7 e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, aux_sym_2211 (g k i) ≤ c) :
    Real.log (aux_sym_109 (aux_sym_6273 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have aux_sym_8036 : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (AuxNs5864.aux_le_lem_7573 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × AuxNs1909 F) × (ι × AuxNs1909 F) => (aux_sym_6273 e g p.1 p.2).natAbs)
  rw [aux_sym_109, hp]
  rcases Nat.eq_zero_or_pos (aux_sym_6273 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (finrank_exp_le_of_matrix_lem e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (aux_sym_2211 (g p.1.1 p.2.1)) := by
    rw [aux_sym_2211, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem finrank_log_le_of_matrix_lem (d : AuxNs273 A) (he : numberFieldFinrankExpDef_7 e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.AuxNs457 S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, aux_sym_2211 (g k i) ≤ c) :
    d.deg (auxDef_12118 aux_sym_8134 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + aux_sym_9469 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (auxDef_12118 aux_sym_8134 e (S.map (aux_sym_137 g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := AuxNs5864.finrank_lt_lem_4 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (aux_sym_137 g) : B.M.Sub ι) = S := AuxStruct26.Sub.aux_eq_lem_16641 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := auxDef_12118 aux_sym_8134 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := aux_lem_13976 aux_sym_8134 e hS
  have h := d.aux_sym_4418 (aux_sym_6273 e g) Y hY (matrix_injective_lem_26 e hg)
  rw [← of_matrix_lem_234 aux_sym_8134 e g S] at h
  have h_step_13495 := AuxNs5466.aux_le_lem_8962 (aux_sym_6273 e g) hY
  have hlg : aux_sym_3844.aux_sym_6360 Y ≤ m * (D + D) := by
    refine (aux_sym_3844.aux_sym_4351.monotone le_top).trans_eq ?_
    rw [aux_sym_3844.aux_eq_lem_930, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (AuxNs5864.aux_le_lem_7573 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have h_step_46413 : 0 ≤ Real.log (aux_sym_109 (aux_sym_6273 e g)) := Real.log_natCast_nonneg _
  have aux_sym_5417 := finrank_log_le_of_matrix_lem_2 e he g c hc
  have aux_sym_6613 := AuxNs5864.card_le_of_matrix_lem_2 (aux_sym_6273 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at aux_sym_6613
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_step_54600 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have aux_sym_8200 : aux_sym_3844.aux_sym_6360 Y * Real.log (aux_sym_109 (aux_sym_6273 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg aux_sym_5417 h_step_46413 (by positivity)
  have h_step_23288 : 0 ≤ m * (D + D) := by positivity
  have h_step_45622 : matrixLogFinsetDef (aux_sym_6273 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    aux_sym_6613.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) h_step_23288)
  have hr := AuxNs5864.aux_le_lem_5758 F
  have hr' : 0 ≤ m * (D + D) * numberFieldFinrankLogDef_102 F := mul_nonneg h_step_23288 hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold aux_sym_9469
  nlinarith

end AuxNs5333

end aux_sym_5167.aux_sym_10058
