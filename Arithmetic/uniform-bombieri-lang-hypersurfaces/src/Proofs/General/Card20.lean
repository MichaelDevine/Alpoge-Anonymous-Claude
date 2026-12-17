import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe10

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3711.V
open aux_sym_9017
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_6746 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (sub : aux_sym_9017.auxDef_6731) (down : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (pow : aux_sym_9017.auxDef_12860) (cmp : aux_sym_9017.auxDef_10406) (aux_sym_7594 : aux_sym_9017.AuxNs6879) : AuxNs2186.V.aux_sym_2593 := by
  intro aux_sym_3308 aux_sym_4242 aux_sym_2134 en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ aux_sym_3431 g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  have := aux_sym_7755 k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine aux_decl_21 (q := aux_sym_7787) (s := s) sub down aux_sym_4751 pow cmp aux_sym_7594 (IsAlgClosed.lift (R := ℚ) (S := aux_sym_7787) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ aux_sym_10320 d₀ h_step_40872 g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ aux_sym_3431 g
  have := aux_sym_7755 aux_sym_7787 k₀
  have := aux_sym_7755 k₀ Ω₀
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := d₀.aux_decl_19
  obtain ⟨D, aux_sym_9992, -⟩ := (aux_sym_7649 Ω₀ R₀ aux_sym_9087 _ y₀ aux_sym_6691).1
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := aux_lem_14135 d₀.aux_sym_5436 d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (aux_sym_2134 (aux_sym_4242 aux_sym_3308) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D aux_sym_5404 aux_sym_8407 aux_sym_9992 h_step_40872 g₀ ⟨c1.trans c2, aux_sym_7014, aux_sym_619, aux_sym_10320, aux_sym_2634, aux_sym_6603⟩
  exact ⟨m, m0, (aux_sym_373 rfl u).trans hn, h⟩
end AuxNs2186.AuxNs3711.V
