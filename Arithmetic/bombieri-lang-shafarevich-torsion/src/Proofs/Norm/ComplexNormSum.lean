module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

private lemma complex_sum_lem_6 {g : ℕ} (M k : ℕ) (c : aux_sym_10374 g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_eq_lem_52 {g : ℕ} (M k : ℕ) (c : aux_sym_10374 g M) :
    ‖complexExpSumDef_5 M k c‖ = 1 := by
  rw [complexExpSumDef_5, complex_sum_lem_6]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma aux_eq_lem_11982 {g M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M) :
    auxDef_13416 hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [auxDef_13416, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma aux_eq_lem_14654 {g M : ℕ} (c : aux_sym_10374 g M) : complexExpSumDef_5 M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [complexExpSumDef_5, h]

theorem aux_lem_8152 : normDef_21 :=
  fun _ _ hM k => ⟨norm_eq_lem_52 _ k, aux_eq_lem_11982 hM, aux_eq_lem_14654⟩

end aux_sym_5167.aux_sym_6953
