import Proofs.Finset.LogFinsetCard3
import Proofs.Topology.FilterLogNnrealLe3

noncomputable section
namespace aux_sym_5167.AuxNs258
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020 E E.AuxNs5582 E.AuxNs6906

theorem of_log_lem_38 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t) (aux_sym_5952 : t ^ auxDef_13677 n ≤ J)
    (aux_sym_5417 : Real.log J ≤ t) : aux_sym_6058 n (auxDef_12698 n) (auxDef_12698 n * auxDef_1777 n) 2000 J t := by
  have m0 : (0 : ℝ) ≤ aux_sym_5687 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ aux_sym_5687 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have aux_sym_1112 : 2000 ≤ aux_sym_5687 2000 n := le_max_right _ _
  have aux_sym_8728 : (aux_sym_5687 2000 n : ℝ) + 1 ≤ ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have aux_sym_9569 : ∀ k ≤ auxDef_13677 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952
  have aux_sym_8307 : t ≤ J := by simpa using aux_sym_9569 1 (by unfold auxDef_13677; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (auxDef_12698 n * auxDef_1777 n) ≤ J := aux_sym_9569 _ (by unfold auxDef_13677; omega)
  have aux_sym_9729 : ((auxDef_12698 n * auxDef_1777 n : ℕ) : ℝ) ≤ t :=
    calc ((auxDef_12698 n * auxDef_1777 n : ℕ) : ℝ) ≤ (auxDef_12698 n * auxDef_1777 n : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (auxDef_12698 n * auxDef_1777 n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := aux_sym_5417
  exact ⟨aux_sym_5417, by linarith, by unfold auxDef_12698; omega, ⟨aux_sym_9729, by linarith, by nlinarith⟩, hC,
    aux_sym_9569 _ (by unfold auxDef_13677; omega)⟩

theorem aux_decl_928 : auxDef_9135 := by
  intro hL A d hc n J t 𝔖 hn hT aux_sym_5952 aux_sym_5417 h𝔖 card
  have hB := of_log_lem_38 hT aux_sym_5952 aux_sym_5417
  have h_step_24029 : (20 : ℝ) ≤ t := by linarith [hB.fld_360.2.1, Nat.cast_nonneg (α := ℝ) n]
  have aux_sym_9569 : ∀ k ≤ auxDef_13677 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952
  have lifts := hL d hc n J t hn hT hB.fld_1602 aux_sym_5417
  have small : 3 * AuxNs5582.aux_sym_36 t < 1 - 1 / 2 := by
    have : AuxNs5582.aux_sym_36 t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_step_24029) 2
    linarith
  obtain ⟨ζ, ζ', aux_sym_7346, aux_sym_5309⟩ := aux_le_lem_4128 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.fld_723])
    (by linarith) small (aux_sym_9569 _ (by unfold auxDef_13677; omega)) (by linarith [hB.aux_sym_1946]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := AuxNs5582.AuxNs1686.aux_lem_8001 (aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_21513 aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_6472)
    (AuxNs5582.AuxNs1686.aux_lem_17485 AuxNs5582.AuxNs1686.aux_lem_33444) (AuxNs5582.AuxNs1686.aux_lem_27320 aux_sym_5167.E.AuxNs1686.aux_lem_24853)
    AuxNs5582.AuxNs1686.aux_lem_21140 AuxNs5582.AuxNs1686.AuxNs3910.aux_lem_3709
    ⟨auxDef_12698 n, auxDef_12698 n * auxDef_1777 n, 2000, J, t, hc, hB, ζ, ζ', aux_sym_7346, aux_sym_5309⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end aux_sym_5167.AuxNs258
