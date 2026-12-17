module
public import Proofs.NumberField.NumberFieldMvpolyFinrank92
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq4
public import Proofs.NumberField.NumberFieldMatrixDetEq9

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Height aux_sym_4157

private theorem intermediate_field_eq_of_number_field_finrank_lem {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem aux_lem_6216 : auxDef_10080 := by
  intro hS K _ _ x hK hx
  obtain ⟨h_step_6378, D, hD, hint, h_step_44809⟩ := hS K x
  set H := mulHeight₁ x with h_step_41540
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul h_step_44809 ((norm_embedding_le_house x φ).trans h_step_6378) (norm_nonneg _)
      (by linarith)
  have hdisc := aux_lem_16943 K _ (H ^ 2) (one_le_pow₀ hH) hint
    (intermediate_field_eq_of_number_field_finrank_lem hK hy) hbound
  have h_step_39491 : Real.log H = 2 * ht x := by
    rw [h_step_41540, finrank_exp_eq_lem, hK, Real.log_exp]
    norm_num
  have h_step_27271 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, h_step_27271, h_step_39491, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end AuxNs3019.AuxNs4487
