import Proofs.General.LogCard4
import Proofs.ZMod.ZmodPrimeCardLe2
import Proofs.Finset.FinsetCardLe17
import Proofs.General.AuxEqLemmas35

noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 E E.AuxNs6720

theorem aux_lem_10227 (scale : logDef_96) (hL : logFinsetCardDef_2) {T : AuxNs4834} {aux_sym_5190 : T.V → ℝ}
    {s : AuxNs4096.AuxStruct286} {m Q₀ : ℕ} {J : ℝ} (hyp : AuxNs3967.AuxNs327 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k)
    (aux_sym_5952 : auxDef_3990 T.n m ≤ J) (h_step_38679 : (100 * m ^ 3) ^ 12 ≤ Q₀) : zmodPrimeDef_6 T aux_sym_5190 s m Q₀ J := by
  obtain ⟨aux_sym_1403⟩ := G.aux_sym_1987
  obtain ⟨A⟩ := aux_nonempty_lem_94 aux_sym_1403
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  obtain ⟨-, n0, hQ, h_step_46465⟩ := aux_sym_4781.AuxStruct286.aux_le_lem_8539 hyp
  have aux_sym_8728 : 10 ^ 6 * (aux_sym_4781.auxDef_12177 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_step_46465
    have h₁ : aux_sym_4781.auxDef_12177 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold aux_sym_4781.auxDef_12177; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (aux_sym_4781.auxDef_12177 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_40429, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [auxDef_3990, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) aux_sym_5952)
  have hT : 10 ^ 6 * ((aux_sym_4781.auxDef_12177 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_40429
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 aux_sym_8728)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := aux_sym_4781.AuxStruct286.card_le_lem_268 (of_log_lem_15 hT hK (log_le_lem_767 n0 hT hK depth)) hQ h_step_46465 h_step_40429
  obtain ⟨S, num, aux_sym_7269, sizes⟩ := hL d (aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_7009 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact aux_lem_2634 ⟨num, aux_sym_7269, hQ, n0, h_step_46465, h_step_40429, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans aux_sym_5952) h_step_38679

theorem aux_lem_6336 : auxDef_6627 := fun scale hL T _ _ m _ hyp hl aux_sym_5952 =>
  have hQ := (aux_sym_4781.AuxStruct286.aux_le_lem_8539 hyp).2.2.1
  aux_lem_10227 scale @hL hyp hl aux_sym_5952
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold auxDef_154; omega) _))

end aux_sym_5167.AuxNs6095
