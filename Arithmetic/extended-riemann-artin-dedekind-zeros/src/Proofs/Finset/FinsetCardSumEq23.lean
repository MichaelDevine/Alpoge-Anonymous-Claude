module
public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.ZMod.ZmodFinsetCardLe13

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
  have := prod_eq_lem_110 (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def auxDef_11322 (e : J → J') (e' : AuxStruct224 → h_step_12394) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : J' × ((Bool ⊕ h_step_12394) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : AuxStruct224 → h_step_12394} {y y' : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F}
lemma aux_eq_lem_4400 (he : e.Injective) (aux_sym_7719 : e'.Injective) (j t) :
    auxDef_11322 e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap aux_sym_7719).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma aux_eq_lem_7505 {j} (h : auxDef_11322 e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [auxDef_11322, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma aux_eq_zero_lem_1100 {j} {k : h_step_12394} (hk : ¬ ∃ a, e' a = k) : auxDef_11322 e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma aux_iff_lem_485 (he : e.Injective) (aux_sym_7719 : e'.Injective) (i j) :
    (∀ k, auxDef_11322 e e' y (e i, .inl (.inr k)) = auxDef_11322 e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (aux_eq_lem_4400 he aux_sym_7719 i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (aux_eq_lem_4400 he aux_sym_7719 j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (aux_eq_lem_4400 he aux_sym_7719 i (.inl (.inr a))).trans ((h a).trans (aux_eq_lem_4400 he aux_sym_7719 j (.inl (.inr a))).symm)
  · rw [aux_eq_zero_lem_1100 hk, aux_eq_zero_lem_1100 hk]
private lemma aux_eq_lem_5534 (he : e.Injective) (aux_sym_7719 : e'.Injective) : aux_sym_7730 (auxDef_11322 e e' y) = aux_sym_7730 y :=
  aux_eq_lem_10622 he (fun _ h => aux_eq_lem_7505 h) (fun j b => aux_eq_lem_4400 he aux_sym_7719 j (.inl (.inl b)))
    (fun j k => aux_eq_lem_4400 he aux_sym_7719 j (.inr k)) (aux_iff_lem_485 he aux_sym_7719)
end

lemma aux_lem_7373 {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, aux_sym_9419 (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : AuxNs5492 1 0 1 f g := by
  have hl : aux_sym_9419 fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, aux_sym_294 (x c (.inr ()) = 0), r, by simp,
    aux_sym_4497.aux_decl_367 (aux_sym_8141 hl hl hl fun a _ _ => a = 0), fun x => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _, hr, fun x => ?_⟩
  have e : ∀ u : zmodDef T → Unit → F, (∏ c, aux_sym_294 (u c () = 0) : aux_sym_7418) = aux_sym_294 (u = 0) := fun u => by
    rw [prod_eq_lem_128]
    exact aux_eq_lem_4920 ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, sum_eq_lem_921, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype AuxStruct224] [Fintype h_step_12394]

lemma of_card_lem_54 (aux_sym_5952 : card J ≤ card J') (hK : card AuxStruct224 ≤ card h_step_12394) :
    AuxNs5492 1 0 1 (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Q) (J := J') (AuxStruct224 := h_step_12394) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le aux_sym_5952
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine aux_lem_7373 (fun z (qp : Q × J' × ((Bool ⊕ h_step_12394) ⊕ Kv)) => auxDef_11322 e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => aux_lem_2087 _ _ _) fun x => ?_
  simp only [prodDef_5, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (aux_eq_lem_5534 e.injective e'.injective).symm

lemma of_card_lem_65 (aux_sym_5952 : card J ≤ card J') :
    AuxNs5492 1 0 1 (auxDef_5452 (T := T) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv)) (auxDef_5452 (J := J') (AuxStruct224 := AuxStruct224) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le aux_sym_5952
  refine aux_lem_7373 (fun z (p : J' × ((Bool ⊕ AuxStruct224) ⊕ Kv)) => auxDef_11322 e id (fun p => z (.inl p)) p)
    (fun _ => aux_lem_2087 _ _ _) fun x => ?_
  simp only [auxDef_5452, Sum.elim_inl]
  symm
  refine aux_eq_lem_10622 (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => aux_eq_lem_4400 (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => aux_eq_lem_4400 (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => aux_iff_lem_485 (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := aux_eq_lem_7505 (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def aux_sym_4713 (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma card_prod_of_sum_lem_3 [Fintype A] [Fintype G] {f : (ι → F) → aux_sym_7418} {g : (κ → F) → aux_sym_7418} {L : (ι ⊕ A → F) → aux_sym_7418}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : aux_sym_5976 s L) (sg : ∀ x, AuxNs5954 (L x)) (hr : ∀ n k, aux_sym_9419 (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    AuxNs5492 (card Q * s) 0 (card Q * card A) (fun x : zmodDef T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : zmodDef T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (aux_sym_4713 q (z c)), fun w aux_sym_8633 => r (aux_sym_4713 aux_sym_8633.1.1 w) aux_sym_8633.1.2 aux_sym_8633.2,
    by simp, aux_sym_4497.aux_decl_367 (card_prod_lem_3 (Φ := fun q w => L (aux_sym_4713 q w)) fun q => aux_lem_33111 (aux_lem_20789 hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_decl_100 fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (sum_prod_eq_lem_34 (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (sum_eq_lem_59 fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← sum_prod_eq_lem_34]
    refine sum_congr rfl fun u _ => ?_
    simp only [aux_sym_4713, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end aux_sym_4249.AuxNs385.AuxNs1120
