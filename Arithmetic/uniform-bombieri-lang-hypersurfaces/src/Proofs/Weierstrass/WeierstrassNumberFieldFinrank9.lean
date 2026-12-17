import Proofs.General.AuxLemmas1008
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe5
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe6

namespace aux_sym_5167.AuxNs404.AuxNs248

open AuxNs3019 AuxNs3019.AuxNs273 aux_sym_5167.AuxNs404.AuxNs267 Module

theorem aux_lem_4635 {D D' : ℕ} (h : D ≤ D') : aux_sym_8266.numberFieldFinrankDef_59 D (auxDef_11829 D') 1 :=
  fun _ _ _ hF t h0 h1 => finrank_le_lem_26 (hF.trans h) t h0 h1

theorem aux_le_lem_7418 (D : ℕ) : (1 : ℝ) ≤ auxDef_11829 D :=
  Nat.one_le_cast.2 (one_le_two.trans (aux_le_lem_3239 D))

theorem aux_lem_7891 : weierstrassNumberFieldFinrankDef_71 auxDef_4063 :=
  of_weierstrass_number_field_lem fun _ _ _ _ _ _ _ hm h_step_35176 hN =>
    finrank_le_lem_57 (aux_le_lem_7418 _) (aux_lem_4635 (Nat.mul_le_mul_left 6 hm)) h_step_35176 hN

theorem finrank_le_of_weierstrass_number_field_lem_3 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (h_step_35176 : ¬ aux_sym_8266.weierstrassEvalDef W) (hN : aux_sym_8266.weierstrassAlgHomDef_3 W N) : N ≤ auxDef_4063 (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (aux_sym_8266.aux_sym_2312 (auxDef_11829 (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ (2 * 180 : ℝ) :=
    aux_sym_8266.AuxNs6310.aux_lem_22641 _ 1 (aux_le_lem_7418 _) K (aux_lem_4635 le_rfl) W N h_step_35176 hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (aux_le_lem_243 le_rfl)
  generalize aux_sym_8266.aux_sym_5336 + 2 = k at h1 ⊢
  exact_mod_cast h1

end aux_sym_5167.AuxNs404.AuxNs248

theorem strongUniformity : StrongUniformityInternal :=
  aux_sym_5167.AuxNs404.AuxNs248.aux_lem_12542
    (aux_sym_5167.AuxNs404.AuxNs248.aux_lem_9505 _ aux_sym_5167.AuxNs404.AuxNs248.aux_lem_7891)
