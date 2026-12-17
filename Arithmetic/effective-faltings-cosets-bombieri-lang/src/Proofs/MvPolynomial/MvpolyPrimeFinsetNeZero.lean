module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly119

@[expose] public section

noncomputable section

namespace AuxNs3019

open Finset

private lemma ne_zero_of_mvpoly_lem_33 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : mvpolyDef_160 G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma aux_lem_8236 : mvpolyDef_109 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := ne_zero_of_mvpoly_lem_33 hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have h_step_18726 : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases h_step_40890 : aux_sym_5866 G z a b = 0
  · rw [h_step_40890, Nat.cast_zero]
    positivity
  · classical
    have aux_sym_8036 : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply h_step_40890
      unfold aux_sym_5866
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := aux_sym_8036
    obtain ⟨_, p, _, h_step_2415, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have h_step_49394 : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have aux_sym_1439 : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (h_step_2415.trans_le h_step_49394).le
    have h_step_28292 : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ h_step_18726]
      linarith
    have hle : (aux_sym_5866 G z a b : ℝ) ≤ #(Icc a b) := by
      unfold aux_sym_5866
      exact_mod_cast Finset.card_filter_le _ _
    calc (aux_sym_5866 G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right h_step_28292 hcard0

theorem aux_lem_33342 : auxDef_7106 := by
  intro aux_sym_5024 n
  induction n with
  | zero => exact aux_lem_8236
  | succ n ih => exact aux_sym_5024 n ih

end AuxNs3019
