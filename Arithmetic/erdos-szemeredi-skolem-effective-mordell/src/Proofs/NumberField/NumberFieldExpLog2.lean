module
public import Proofs.NumberField.NumberFieldPlaceFinrank42
public import Proofs.MvPolynomial.MvpolyFinsetEval

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def auxDef_13434 : Prop := ∀ κ C : ℝ, κ < 3 → ¬ AuxNs3019.finsetSumProdDef_9 4 κ C

theorem exp_lem_52 {A : ℕ → ℕ → ℕ → ℕ} (hN : auxDef_7604 A) (aux_sym_5944 : logFinsetProdDef)
    (h2 : logFinsetDef_2) (n t : ℕ) (hn : 2 ≤ n) :
    AuxNs3019.finsetSumProdDef_9 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd h_step_48919 i
  have aux_sym_8036 : ∀ j, a j ≠ 0 := by
    intro j hj
    have := h_step_48919 {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := aux_sym_5944 n a hgcd aux_sym_8036
  have h_step_39897 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have h_step_50090 : finsetSumDef_128 (fun j => (a j : ℚ)) := by
    intro I hI h_step_33445 h
    apply h_step_48919 I hI h_step_33445
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_step_39897 h_step_50090
  rw [hH, h2.2] at key
  have h_step_3470 : aux_sym_4157.aux_sym_9553 ((∏ j, a j).natAbs) = prodDef_16 (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [h_step_3470]
  have hr0 : (0 : ℝ) < prodDef_16 (∏ j, (a j).natAbs) := by linarith
  have aux_sym_6142 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (aux_sym_8036 i)
  have hsup : 0 < aux_sym_7327 a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU aux_sym_6142
  calc |(a i : ℝ)| ≤ aux_sym_7327 a := hle i
    _ = Real.exp (Real.log (aux_sym_7327 a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (prodDef_16 (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (prodDef_16 (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end aux_sym_5167.AuxNs191.AuxNs380
