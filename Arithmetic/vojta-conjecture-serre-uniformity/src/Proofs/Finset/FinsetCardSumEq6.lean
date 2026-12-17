module

public import Proofs.Finset.FinsetCardSumDefs2
public import Proofs.Finset.FinsetCardSumLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs1120
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι κ A G Q J J' AuxStruct224 h_step_12394 Kv : Type} {T s : ℕ}

lemma aux_eq_lem_10622 {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ h_step_12394) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : aux_sym_7730 y' = aux_sym_7730 y := by
  refine (prod_eq_lem_110 (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def auxDef_11322 (e : J → J') (e' : AuxStruct224 → h_step_12394) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : J' × ((Bool ⊕ h_step_12394) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : AuxStruct224 → h_step_12394} {y y' : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F}
lemma aux_eq_lem_4400 (he : e.Injective) (aux_sym_7719 : e'.Injective) (j t) :
    auxDef_11322 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap aux_sym_7719).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma aux_eq_lem_7505 {j} (h : auxDef_11322 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [auxDef_11322, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma aux_iff_lem_485 (he : e.Injective) (aux_sym_7719 : e'.Injective) (i j) :
    (∀ k, auxDef_11322 e e' y (e i, .inl (.inr k)) = auxDef_11322 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (aux_eq_lem_4400 he aux_sym_7719 i (.inl (.inr k))).symm.trans ((h _).trans (aux_eq_lem_4400 he aux_sym_7719 j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (aux_eq_lem_4400 he aux_sym_7719 i (.inl (.inr t))).trans ((h _).trans (aux_eq_lem_4400 he aux_sym_7719 j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) i, auxDef_11322 e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma aux_lem_7373 {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, aux_sym_9419 (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : AuxNs5492 1 0 1 f g := by
  have z : aux_sym_9419 fun x : ι ⊕ Unit → F => x (.inr ()) := .aux_sym_353 _
  refine ⟨Unit, inferInstance, _, r, by simp, aux_sym_4497.aux_decl_367 (aux_sym_8141 z z z fun a _ _ => a = 0),
    fun x => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_eq_lem_921 (0 : zmodDef T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_eq_lem_128]
  exact congrArg (· * _) (aux_eq_lem_4920 (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype AuxStruct224] [Fintype h_step_12394]

lemma of_card_lem_54 (aux_sym_5952 : card J ≤ card J') (hK : card AuxStruct224 ≤ card h_step_12394) :
    AuxNs5492 1 0 1 (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Q) (J := J') (AuxStruct224 := h_step_12394) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le aux_sym_5952
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine aux_lem_7373 (fun x p => auxDef_11322 e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => aux_lem_2087 _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (aux_eq_lem_10622 (y' := auxDef_11322 e e' fun o => x g (q, o)) e.injective (fun j => aux_eq_lem_7505) ?_ ?_ ?_).symm
  · exact fun j b => aux_eq_lem_4400 e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => aux_eq_lem_4400 e.injective e'.injective j (.inr k)
  · exact aux_iff_lem_485 e.injective e'.injective

lemma of_card_lem_65 (aux_sym_5952 : card J ≤ card J') :
    AuxNs5492 1 0 1 (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv)) (auxDef_5452 (J := J') (AuxStruct224 := AuxStruct224) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le aux_sym_5952
  have he := e.injective
  have hi : Function.Injective (id : AuxStruct224 → AuxStruct224) := Function.injective_id
  refine aux_lem_7373 (fun x => auxDef_11322 e id fun o => x (.inl o)) (fun p => aux_lem_2087 _ _ _) fun x => ?_
  refine (aux_eq_lem_10622 (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := aux_eq_lem_7505 a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => aux_eq_lem_4400 he hi j.2 (.inl (.inl b))
  · exact fun j k => aux_eq_lem_4400 he hi j.2 (.inr k)
  · exact fun i j => aux_iff_lem_485 (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma card_prod_of_sum_lem_3 [Fintype A] [Fintype G] {f : (ι → F) → aux_sym_7418} {g : (κ → F) → aux_sym_7418} {L : (ι ⊕ A → F) → aux_sym_7418}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : aux_sym_5976 s L) (sg : ∀ x, AuxNs5954 (L x)) (hr : ∀ n k, aux_sym_9419 (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    AuxNs5492 (card Q * s) 0 (card Q * card A) (fun x : zmodDef T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : zmodDef T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    aux_sym_4497.aux_decl_367 (card_prod_lem_3 fun q => aux_lem_20789 hL (res q)), fun x => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_decl_100 fun _ => sg _,
    fun p => (hr _ _).aux_sym_9758 _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : zmodDef T → Q → (A → F) → aux_sym_7418 := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_prod_eq_lem_34 fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_prod_eq_lem_34 (Ψ h)).symm.trans (sum_eq_lem_59 fun u => ∏ q, Ψ h q (u q)).symm

end
end aux_sym_4249.AuxNs385.AuxNs1120
