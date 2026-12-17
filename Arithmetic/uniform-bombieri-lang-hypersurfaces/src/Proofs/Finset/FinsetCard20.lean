import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankLe6
import Proofs.Finset.SubalgebraFinsetIff
set_option autoImplicit false
namespace AuxNs2186.AuxNs6587.W
open AuxNs2186.W aux_sym_9017

theorem aux_sym_4265 (aux_sym_8551 : aux_sym_9017.auxDef_13503) : AuxNs2186.W.cardDef_58 := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => aux_sym_5701.mono (j := 5) (.mul (.aux_decl_289 .aux_decl_256) (.aux_decl_289 (.pow (.mul .aux_decl_256 (.aux_decl_289 .aux_decl_256)) .aux_decl_256))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι _ x top hs l u ⟨_, u0, aux_sym_1573, aux_sym_10069⟩ t _ w hw dep
  obtain ⟨A, aux_sym_2105, d, e⟩ := aux_sym_216 (n := Fintype.card σ) (s := s) x top (by rw [← aux_sym_4243.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b aux_sym_3389 =>
    ⟨aux_sym_4644 D (l * b), u ^ b, pow_ne_zero _ u0, (aux_sym_8551 k K fg σ z D aux_sym_4243 _).1, aux_sym_10069 b aux_sym_3389, fun τ _ y a hy ha => aux_iff_lem_279.2 fun O hO => by
      have aux_sym_8407 := (AuxNs2186.AuxNs6587.aux_sym_2116 (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((aux_sym_1573 O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le aux_sym_8407.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (AuxNs2186.AuxNs6587.le_of_submodule_alg_hom_lem_3 O hO.2 aux_sym_8407.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ aux_sym_8407.1 ha⟩) w hw dep
  refine ⟨A, aux_sym_2105, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end AuxNs2186.AuxNs6587.W
