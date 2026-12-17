module

public import Proofs.Finset.FinsetCardOptionLe2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209
variable {ι : Type} {l aux_sym_1352 : ℕ}

lemma aux_lem_14206 (sh : Fin l → ι) (u : zmodDef l → ι) :
    aux_sym_6047 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have aux_sym_5799 := card_eq_lem_169 (ι := ι ⊕ zmodDef l) (σ := l + 1) (J := zmodDef l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (aux_sym_9419.aux_sym_353 (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => aux_sym_9419.aux_sym_353 (.inr p)) fun p _ => aux_sym_9419.aux_sym_353 (.inl (u p))
  refine aux_sym_5799.mono (by simp) fun x => aux_eq_lem_4920 ?_
  simp only [funext_iff, forall_const]
  rfl

lemma aux_eq_lem_15559 (h_step_13632 : Fin aux_sym_1352 → ι) (c : Fin aux_sym_1352 → F) :
    aux_sym_6047 (5 * aux_sym_1352 + 1) fun x (_ : Unit) => aux_sym_294 ((fun i => x (h_step_13632 i)) = c) := by
  have cmp := AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 aux_sym_1352 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (h_step_13632 i)) - c i) (b := fun _ => 0)
    (fun i => (aux_sym_9419.aux_sym_353 (Sum.inl (h_step_13632 i))).map (· - c i)) (fun _ => aux_sym_9419.const _) (aux_sym_9419.const 1) (aux_sym_9419.aux_sym_353 (.inr ()))
  refine aux_lem_33111 cmp fun x => aux_eq_lem_4920 ?_
  have zero : aux_sym_8261 (0 : Fin aux_sym_1352 → F) = 0 := by simp [aux_sym_4844]
  have gate : aux_sym_8261 (fun i => x (.inl (h_step_13632 i)) - c i) = aux_sym_8261 (0 : Fin aux_sym_1352 → F) ↔ (fun i => x (.inl (h_step_13632 i))) = c := by
    simp only [aux_injective_lem_145.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, aux_iff_lem_858, Unique.forall_iff]

end
end aux_sym_4249.AuxNs385
