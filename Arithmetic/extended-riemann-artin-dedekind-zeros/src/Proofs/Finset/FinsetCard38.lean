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
    aux_sym_6047 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold aux_sym_6047
  refine (card_eq_lem_169 (ι := ι ⊕ zmodDef l) (J := zmodDef l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (aux_sym_9419.aux_sym_353 _).map (j k + ·)) (fun _ _ => aux_sym_9419.aux_sym_353 _) (fun _ _ => aux_sym_9419.aux_sym_353 _)).mono
    (by simp) fun x => aux_eq_lem_4920 ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma aux_eq_lem_15559 (h_step_13632 : Fin aux_sym_1352 → ι) (c : Fin aux_sym_1352 → F) :
    aux_sym_6047 (5 * aux_sym_1352 + 1) fun x (_ : Unit) => aux_sym_294 ((fun i => x (h_step_13632 i)) = c) := by
  unfold aux_sym_6047
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (ZmodFinsetNs5.aux_iff_lem_1013 aux_sym_1352 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (h_step_13632 i)) + c i)
    (b := fun _ _ => 0) (fun i => (aux_sym_9419.aux_sym_353 _).map (· + c i)) (fun _ => aux_sym_9419.const 0) (aux_sym_9419.const 1)
    (aux_sym_9419.aux_sym_353 (.inr ()))).mono
    le_rfl fun x => aux_eq_lem_4920 ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, aux_iff_lem_858, aux_injective_lem_145.eq_iff]
  simp [aux_sym_4844, funext_iff, h2]

end
end aux_sym_4249.AuxNs385
