import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEq10

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5044.C
open IntermediateField Set Module Submodule Filter

theorem aux_sym_1457 (aux_sym_2313 : AuxNs2186.C.intermediateFieldSubmoduleDef) (aux_sym_1193 : aux_sym_9017.auxDef_3595) : AuxNs2186.C.auxDef_1838 := by
  intro k K _ _ _ _ fg g n e U τ aux_sym_1959 _ g1 t0 aux_sym_5420 h
  refine aux_decl_49 aux_sym_1193 (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 aux_sym_5420 h (fun F _ _ _ _ d aux_sym_9054 g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((aux_sym_1193 k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : aux_sym_9017.AuxNs15 F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := aux_sym_1959
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, aux_sym_3336, T, aux_sym_8380, j', aux_sym_7167, N, cn, b, l⟩ := aux_sym_2313 F K f1 g d e d0 _ f2 (aux_sym_9017.AuxNs1228.aux_lem_13466 g1 subset_span)
    have aux_sym_10170 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3336.ne'
    refine ⟨F', ne, g', j, aux_sym_3336, T / j, by positivity, ?_, j * j', Nat.mul_pos aux_sym_3336 aux_sym_7167, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos aux_sym_8380 aux_sym_7167).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, aux_sym_1111, aux_sym_9017.aux_sym_332, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ aux_sym_10170, aux_sym_9017.aux_sym_332, aux_sym_9017.aux_sym_332]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ aux_sym_10170]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, aux_sym_9017.aux_sym_332, span_eq]
end AuxNs2186.AuxNs5044.C
