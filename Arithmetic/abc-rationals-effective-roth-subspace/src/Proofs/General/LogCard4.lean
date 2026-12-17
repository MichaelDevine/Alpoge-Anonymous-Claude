import Proofs.Finset.LogFinsetCard25
import Proofs.Topology.PrimeFilterNnreal2
import Proofs.Prime.PrimeLogFinset3
import Proofs.Topology.FilterNnrealSumLe2
import Proofs.Finset.ExpLogNnreal3
import Proofs.Topology.PrimeFilterNnrealLe3
import Proofs.Topology.PrimeFilterNnrealLe4
import Proofs.Metric.DistNnrealFinsetLe7

noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020 E E.AuxNs5582 E.AuxNs6720

theorem of_log_lem_15 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1) ^ 3 ≤ t) (aux_sym_5952 : t ^ (auxDef_154 n * 530) ≤ J)
    (aux_sym_5417 : Real.log J ≤ t) : aux_sym_4781.LogStruct7 n (auxDef_154 n) (auxDef_154 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ aux_sym_4781.auxDef_12177 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ aux_sym_4781.auxDef_12177 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have aux_sym_1112 : 2000 ≤ aux_sym_4781.auxDef_12177 2000 n := le_max_right _ _
  have aux_sym_8728 : (aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1 ≤ ((aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have aux_sym_9569 : ∀ k ≤ auxDef_154 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952
  have aux_sym_8307 : t ≤ J := by simpa using aux_sym_9569 1 (by unfold auxDef_154; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (auxDef_154 n * 530) ≤ J := aux_sym_5952
  have aux_sym_9729 : ((auxDef_154 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((auxDef_154 n * 530 : ℕ) : ℝ) ≤ (auxDef_154 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (auxDef_154 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := aux_sym_5417
  exact ⟨aux_sym_5417, by linarith, by unfold auxDef_154; omega, ⟨aux_sym_9729, by linarith, by nlinarith⟩, hC,
    aux_sym_9569 _ (by unfold auxDef_154; omega)⟩

theorem log_le_lem_767 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1) ^ 3 ≤ t) (aux_sym_5952 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ aux_sym_4781.auxDef_12177 2000 n := Nat.cast_nonneg _
  have aux_sym_8728 : (1 : ℝ) ≤ ((aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have aux_sym_7933 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans aux_sym_5952)
  have aux_sym_9569 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem aux_lem_7558 : auxDef_5900 := by
  intro hL A d hc n J t 𝔖 hn hT aux_sym_5952 h_step_32633 h𝔖 card
  have hB := of_log_lem_15 hT aux_sym_5952 (log_le_lem_767 hn hT aux_sym_5952 h_step_32633)
  have h_step_24029 : (20 : ℝ) ≤ t := by linarith [hB.fld_2889.2.1, Nat.cast_nonneg (α := ℝ) n]
  have aux_sym_9569 : ∀ k ≤ auxDef_154 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans aux_sym_5952
  have lifts := hL d hc n J t hn hT hB.fld_2932 h_step_32633
  have small : 3 * AuxNs5582.aux_sym_36 t < 1 - 1 / 2 := by
    have : AuxNs5582.aux_sym_36 t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_step_24029) 2
    linarith
  obtain ⟨ζ, ζ', aux_sym_7346, aux_sym_5309⟩ := aux_le_lem_4128 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.fld_1177])
    (by linarith) small (aux_sym_9569 _ (by unfold auxDef_154; omega)) (by linarith [hB.fld_979]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := AuxNs5582.AuxNs1686.aux_lem_8001 (aux_sym_4781.aux_lem_1181 aux_sym_4781.aux_lem_2957)
    (AuxNs5582.AuxNs1686.aux_lem_17485 AuxNs5582.AuxNs1686.aux_lem_33444) (AuxNs5582.AuxNs1686.aux_lem_27320 aux_sym_4781.aux_lem_27929)
    AuxNs5582.AuxNs1686.aux_lem_21140 AuxNs5582.AuxNs1686.AuxNs3910.aux_lem_3709
    ⟨auxDef_154 n, auxDef_154 n * 530, 2000, J, t, hc, hB, ζ, ζ', aux_sym_7346, aux_sym_5309⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end aux_sym_5167.AuxNs6095
