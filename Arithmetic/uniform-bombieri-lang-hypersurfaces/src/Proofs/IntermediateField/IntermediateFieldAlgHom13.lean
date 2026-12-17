import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleLe
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleIff
set_option autoImplicit false

namespace AuxNs2186.AuxNs4258.C
open IntermediateField aux_sym_9017 aux_sym_9017.AuxNs5970
theorem aux_sym_2313 (aux_sym_8227 : AuxNs2186.C.auxDef_8106) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8814 : aux_sym_9017.auxDef_11301) (aux_sym_10741 : aux_sym_9017.finrankSubmoduleFrequentlyDef) (aux_sym_10406 : aux_sym_9017.aux_sym_10207) (ord : aux_sym_9017.auxDef_6686) (aux_sym_10411 : aux_sym_9017.auxDef_3883) (aux_sym_3273 : aux_sym_9017.auxDef_11856) (cn : aux_sym_9017.eventuallyDef_6) : AuxNs2186.C.intermediateFieldSubmoduleDef := by
  intro k K _ _ _ _ f aux_sym_3431 n aux_sym_7125 n0 U fU h_step_22266
  obtain ⟨n', t, ht, e⟩ := aux_sym_4571 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans aux_sym_7125)
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (aux_sym_8814.1 k K f _ t D hD).1
  have hb := aux_sym_105 fU h_step_22266 fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have aux_sym_6170 : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, aux_sym_3336, a, ha, cp, hs⟩ := (ord k K aux_sym_3431 _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K aux_sym_3431 _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos aux_sym_3336).trans_le ha)
  obtain ⟨F, h_step_46425, aux_sym_10862, hF⟩ := aux_sym_10411 k K aux_sym_3431 _ t D τ _ ty (fU.pow j) a a0 hs
  have aux_sym_5389 : AuxNs15 k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 le_top f))
  obtain ⟨q, t', ht', e'⟩ := aux_sym_4571 aux_sym_5389
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_step_46425 (bot_unique fun x m => aux_sym_3431 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (aux_sym_7649 k F aux_sym_5389 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (aux_sym_8814.1 k F aux_sym_5389 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans aux_sym_7125).le
  obtain ⟨j', p', N, aux_sym_3409, l⟩ := low aux_sym_10741 aux_sym_10406 aux_sym_3273 cn f aux_sym_3431 ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j aux_sym_6170)
    (aux_lem_25430 aux_sym_6170 h_step_22266 aux_sym_3336) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_step_46425, aux_sym_10862, j, aux_sym_3336, 2 * 2 ^ n' * a, by positivity, j', p', N, aux_sym_8227 k K aux_sym_3431 _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (aux_sym_373 n'))))
end AuxNs2186.AuxNs4258.C
