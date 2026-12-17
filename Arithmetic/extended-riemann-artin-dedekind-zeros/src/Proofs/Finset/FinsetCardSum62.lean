module
public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev aux_sym_6424 := Bool ⊕ Unit → F

private def auxDef_7661 : F × F × F ≃ aux_sym_6424 where
  toFun x := Sum.elim (fun c => cond c x.2.1 x.1) fun _ => x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by
    funext c
    rcases c with (_ | _) | _ <;> rfl

def aux_sym_293 (b : aux_sym_6424) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : aux_sym_6424) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def auxDef_501 (act : Prop) (b : aux_sym_6424) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_eq_lem_502 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := by
  exact Fin.sum_univ_two f
lemma sum_eq_lem_768 {K : Type} [AddCommMonoid K] (f : aux_sym_6424 → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  rw [← (auxDef_7661.sum_comp f)]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : Bool ⊕ Bool → aux_sym_7418) (act : Prop)
def aux_sym_6249 (s : optionDef_97) : aux_sym_7418 :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else aux_sym_294 (s = none)
def aux_sym_7898 (b : aux_sym_6424) : aux_sym_7418 := aux_sym_294 (auxDef_501 act b) * if act then ψ (aux_sym_293 b) else 1

variable {ψ act}
lemma aux_lem_13648 {D i : ℕ} {p : AuxNs841} {I : Prop}
    (h : AuxNs2322 D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    AuxNs2322 D i p (act → I) (aux_sym_6249 ψ act) := by
  by_cases ha : act
  · have e : (act → I) = I := propext ⟨fun f => f ha, fun x _ => x⟩
    have g : aux_sym_6249 ψ act = fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) := by
      funext s; simp [aux_sym_6249, ha]
    rw [e, g]; exact h
  · have e : (act → I) = True := propext ⟨fun _ => trivial, fun _ x => absurd x ha⟩
    have g : aux_sym_6249 ψ act = fun s => aux_sym_294 (s = none) := by
      funext s; simp [aux_sym_6249, ha]
    rw [e, g]; exact AuxNs2322.aux_decl_60 p

lemma sum_eq_lem_796 (s : optionDef_97) :
    aux_sym_6249 ψ act s = ∑ b : aux_sym_6424, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * aux_sym_7898 ψ act b := by
  rw [sum_eq_lem_768]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_eq_lem_502, aux_sym_6249, aux_sym_7898, auxDef_501, valid, aux_sym_293, aux_sym_294, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma aux_eq_zero_lem_635 {b : aux_sym_6424} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : aux_sym_7898 ψ act b = 0 := by
  have hn : ¬ auxDef_501 act b := by
    rintro ⟨aux_sym_6589, hz⟩
    by_cases ha : act
    · have h' := ((aux_sym_6589 ha).1 h0).1
      rw [h1] at h' 
      exact one_ne_zero h'
    · have h' := congrFun (hz ha) (.inl false)
      rw [h0] at h'
      exact one_ne_zero h'
  simp [aux_sym_7898, aux_sym_7818 hn]

lemma aux_eq_lem_12511 {b : aux_sym_6424} (h : (aux_sym_293 b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold aux_sym_293 at h
  split_ifs at h with h1 h2 <;> simp_all

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
