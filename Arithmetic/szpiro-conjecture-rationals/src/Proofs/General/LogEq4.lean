module

public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7
public import Proofs.General.AuxLemmas1296

@[expose] public section

namespace AuxNs3019

open Real

private lemma log_eq_lem_39 : Nat.log 2 auxDef_763 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [auxDef_763]

private lemma aux_eq_lem_452 : auxDef_9683 = 178560 := by
  rw [auxDef_9683, logDef_40, log_eq_lem_39]

private lemma aux_lem_10963 {C : ℕ} (hC : C ≤ 200000) (h : weierstrassComplexLogDef_7 C) : weierstrassComplexLogDef_4 := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have aux_sym_5417 : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' aux_sym_5417

theorem aux_lem_25743 : weierstrassComplexLogDef_4 :=
  aux_lem_10963 (by rw [aux_eq_lem_452]; norm_num) aux_lem_17113

end AuxNs3019
