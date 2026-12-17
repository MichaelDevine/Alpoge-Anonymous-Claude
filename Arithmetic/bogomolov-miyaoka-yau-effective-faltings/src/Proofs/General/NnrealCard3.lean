import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_27846 : auxDef_3273 := by
  intro aux_sym_6500 aux_sym_9492 aux_sym_5956 aux_sym_2777 _ aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have h_step_9445 := a.aux_sym_5421 N s t y hN hst hrp
  have hmid : K.aux_sym_7899 y := (aux_sym_2777 K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_step_17052 := (aux_sym_6500 K.S a.F).rep _ _ y _ _ _ hrp.2
  have h_step_46043 : K.S.auxDef_12039 a.F y (N * K.aux_sym_5656 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_step_17052
    exact h_step_17052
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_5952 := hK.aux_lt_lem_956
  have aux_sym_6910 := hK.aux_le_lem_6335
  have aux_sym_10327 := hK.aux_lt_lem_457 10
  have h_step_55551 := hK.aux_lt_lem_457 40
  have h_step_48083 := hK.aux_lt_lem_457 50
  have he0 : 0 ≤ (N : ℝ) * K.aux_sym_5656 50 := mul_nonneg (Nat.cast_nonneg N) h_step_48083.le
  have htop := a.top y (N * K.aux_sym_5656 50) hmid he0 h_step_46043
  unfold AuxStruct6.logDef_120 at htop
  have aux_sym_9871 := ((aux_sym_7655 K hK).2 a.F a.aux_sym_10777 a.aux_sym_662 (aux_sym_9492 K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.aux_le_lem_7539 (show 10 <        59 by norm_num)
  have h_step_14260 := (aux_sym_4745 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) aux_sym_9871 hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : aux_sym_2804 y.aux_sym_2728 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.aux_sym_5656 50 := by
    have hw := ((aux_sym_5956 K dep τ hK hS).nnreal_fld_5 N s t hst).1
    have := (abs_le.1 h_step_14260).2
    linarith
  have hQe : (K.Q : ℝ) * K.aux_sym_5656 10 = K.aux_sym_5656 9 := hK.aux_eq_lem_13852 9
  have h_step_41027 : (K.Q : ℝ) ^ 11 * K.aux_sym_5656 50 = K.aux_sym_5656 39 := hK.aux_eq_lem_9808 (by norm_num)
  have h_step_28278 : K.aux_sym_5656 50 ≤ K.lam := by
    have := hK.aux_le_lem_9100 (show 0 ≤ 50 by norm_num)
    rwa [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at this
  have aux_sym_6475 := hK.aux_le_lem_760 (show 9 < 10 by norm_num)
  have h_step_43622 := hK.aux_le_lem_760 (show 9 < 39 by norm_num)
  have h_step_44269 := hK.aux_le_lem_760 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) aux_sym_5952.le) (zero_le_one.trans aux_sym_6910)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 aux_sym_6910
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 aux_sym_5952.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.aux_sym_5656 10 * K.J * aux_sym_2804 y.aux_sym_2728 ≤
      K.aux_sym_5656 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.aux_sym_5656 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg aux_sym_10327.le aux_sym_5952.le)
  have a2 : K.aux_sym_5656 10 * K.J * (N * K.aux_sym_5656 50) ≤ K.aux_sym_5656 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.aux_sym_5656 10 * K.J * (N * K.aux_sym_5656 50) = (K.aux_sym_5656 10 * K.J * N) * K.aux_sym_5656 50 := by ring
      _ ≤ (K.aux_sym_5656 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h_step_28278 (mul_nonneg (mul_nonneg aux_sym_10327.le aux_sym_5952.le) (Nat.cast_nonneg N))
      _ = K.aux_sym_5656 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.aux_sym_5656 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.aux_sym_5656 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have aux_sym_6438 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.aux_sym_5656 50) =
      K.aux_sym_5656 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h_step_41027]; ring
  have aux_sym_6135 : K.aux_sym_5656 40 * K.J ≤ K.aux_sym_5656 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 h_step_55551.le
  have h_step_54903 := mul_le_mul_of_nonneg_right aux_sym_6475 hP0
  have h_step_35596 := mul_le_mul_of_nonneg_right h_step_43622 hP0
  have h_step_39169 := mul_le_mul_of_nonneg_right h_step_44269 hP0
  have aux_sym_1136 := mul_nonneg (hK.aux_lt_lem_457 9).le hP0
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
