module

public import Proofs.Finset.FinsetCardSum77
public import Foundations.ZMod.ZmodList2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def aux_sym_4640 (u : Fin n ⊕ K → F) : ℕ := aux_sym_8261 fun i => u (.inl i)
def aux_sym_8905 (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ aux_sym_4640 u < aux_sym_4640 v then u else v
def aux_decl_368 (u : Fin n ⊕ K → F) := toLex (aux_sym_4640 u, Fintype.equivFin _ u)
lemma aux_iff_lem_906 {u v : Fin n ⊕ K → F} : aux_decl_368 u = aux_decl_368 v ↔ u = v := by
  simp +contextual [aux_decl_368]

private lemma aux_eq_lem_14192 (u : Fin n ⊕ K → F) : (ofLex (aux_decl_368 u)).1 = aux_sym_4640 u := rfl

private lemma aux_iff_lem_1760 {T σ : ℕ} (c : zmodDef (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma aux_eq_zero_lem_1371 {u} (l : zmodDef u × Fin u) (it : zmodDef u → Fin n ⊕ K → F)
    (h : ∀ p, aux_sym_4640 (it p) = aux_sym_4640 (it (p + l.1)) → it p = it (p + l.1)) :
    auxDef_1534 l (fun p => aux_decl_368 (it p)) = fun p => aux_decl_368 (aux_sym_8905 (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [auxDef_1534, aux_sym_8905]
  rcases lt_trichotomy (aux_sym_4640 (it p)) (aux_sym_4640 (it (p + l.1))) with e | e | e
  · have : aux_decl_368 (it p) ≤ aux_decl_368 (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : aux_decl_368 (it (p + l.1)) ≤ aux_decl_368 (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma aux_iff_lem_858 {a : F} {p : Prop} : a = aux_sym_294 p ↔ (a = 1 ↔ p) := by
  unfold aux_sym_294; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma card_eq_zero_lem_2 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : aux_sym_9419 b) (hu : ∀ k, aux_sym_9419 (u · k))
    (aux_sym_6589 : ∀ k, aux_sym_9419 (v · k)) (ho : ∀ k, aux_sym_9419 (o · k)) : aux_sym_5976 (13 * (n + card K + 1)) fun x =>
      aux_sym_294 ((aux_sym_4640 (u x) = aux_sym_4640 (v x) → u x = v x) ∧ o x = aux_sym_8905 (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, aux_sym_9419 (f · k)) → ∀ k,
      aux_sym_9419 fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).aux_sym_9758 _
  have W (j : Fin 4) : aux_sym_9419 fun y : ι ⊕ Fin 4 → F => y (.inr j) := aux_sym_9419.aux_sym_353 _
  have c (i : Fin 4) (t : F) :=
    ZmodFinsetNs5.aux_iff_lem_1013 n (fun k => L hu (.inl k)) (fun k => L aux_sym_6589 (.inl k)) ((W 0).map fun _ => t) (W i)
  have aux_sym_3145 : (0 : F) ≠ 1 := by decide
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (aux_lem_26413 (aux_lem_26413
    (c 0 0) (c 1 1))
    (aux_sym_8141 (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (aux_sym_8141 (W 3) (hb.aux_sym_9758 Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (card_lem_107 fun k => aux_lem_26413 (aux_lem_26413 (aux_sym_8141 (W 2) (L hu k) (L aux_sym_6589 k) fun r s t => r = 1 → s = t)
      (aux_sym_8141 (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (aux_sym_8141 (W 3) (L ho k) (L aux_sym_6589 k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![aux_sym_294 (aux_sym_4640 (u x) < aux_sym_4640 (v x)), aux_sym_294 (aux_sym_4640 (u x) ≤ aux_sym_4640 (v x)), aux_sym_294 (aux_sym_4640 (u x) = aux_sym_4640 (v x)),
      aux_sym_294 (b x = 0 ↔ aux_sym_4640 (u x) < aux_sym_4640 (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [aux_sym_294, aux_sym_4640, aux_sym_3145]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ aux_sym_4640 (u x) < aux_sym_4640 (v x)) <;> simp [aux_sym_294, aux_sym_3145, aux_sym_8905, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [aux_iff_lem_858, aux_sym_4640] <;> grind

lemma card_eq_of_list_lem {T σ : ℕ} (ly : List (zmodDef (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → zmodDef σ → Fin n ⊕ K → F), (∀ q k, aux_sym_9419 (it · q k)) → ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418,
    AuxNs5964 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = aux_sym_294 (AuxNs184 (fun a => (ofLex a).1) ly fun p =>
        aux_decl_368 (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (zmodDef (T + σ) × Fin (T + σ))) (f : zmodDef (T + σ) → Fin n ⊕ K → F) :
        AuxNs184 (fun a => (ofLex a).1) ly fun p => aux_decl_368 (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l aux_sym_2767 ih => exact ⟨fun p _ => congrArg aux_decl_368 (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [auxDef_1534, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, aux_sym_8938.loc aux_lem_2250, fun x _ => by simp [hP, aux_eq_lem_2840]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, aux_sym_8938.loc aux_lem_2250, fun x _ => by simp [AuxNs184, aux_eq_lem_2840]⟩
  | cons l aux_sym_2767 ih =>
    intro ι ad it aux_sym_6565
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ zmodDef σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => aux_sym_9419.aux_sym_353 _
    obtain ⟨l1, aux_sym_1247⟩ := l
    have : Nonempty (zmodDef T × (ι ⊕ zmodDef σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : zmodDef σ) : aux_sym_9419 fun y : zmodDef T × (ι ⊕ zmodDef σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q aux_sym_1247 := by
      induction aux_sym_1247 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [aux_sym_9419.aux_sym_353 _, aux_sym_9419.const _]
    set a : zmodDef T := fun i => l1 (i.castAdd σ)
    set a' : zmodDef σ := fun i => l1 (i.natAdd T)
    refine ⟨_, aux_sym_8938.mono (sum_lem_71 (aux_lem_7235 (aux_lem_20457 (card_prod_lem_3 fun q => card_eq_zero_lem_2 (hb q)
      (fun k => (aux_sym_6565 q k).aux_sym_9758 fun i => (0, .inl i))
      (fun k => (aux_sym_6565 (q + a') k).aux_sym_9758 fun i => (a, .inl i))
      fun k => aux_sym_9419.aux_sym_353 (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (zmodDef σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← aux_eq_lem_15625, ← prod_eq_lem_133]
    refine ZmodFinsetNs5.sum_eq_lem_914 (fun g r => aux_sym_8905 (Fin.append g r.1 aux_sym_1247 = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : zmodDef T) (q : zmodDef σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [AuxNs184, aux_eq_lem_14192, aux_iff_lem_906, aux_iff_lem_1760, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, aux_eq_zero_lem_1371 (l1, aux_sym_1247)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem aux_lem_17455 : cardDef_97 := by
  intro ι J AuxStruct224 Kv _ _ _ σ T ad tag val aux_sym_5952 ht aux_sym_6589
  rcases isEmpty_or_nonempty J with h_step_35628 | h_step_35628
  · exact ⟨_, aux_sym_8938.loc aux_lem_2250, fun x _ => by simp [aux_eq_lem_2840]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := zmodDef τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : zmodDef τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, h_step_18595, hs⟩ := AuxNs1204.aux_lem_6369 (T + τ)
  obtain ⟨Θ, hΘ, h_step_49177⟩ := card_eq_of_list_lem (n := card AuxStruct224) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin AuxStruct224).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, aux_sym_6589 _ _]
  refine ⟨Θ, aux_sym_8938.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      h_step_18595.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow aux_sym_5952; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card AuxStruct224 + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card AuxStruct224 + card Kv + 1))]
  rw [h_step_49177 x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine aux_eq_lem_4920 ?_
  simp only [aux_eq_lem_14192, aux_iff_lem_906, aux_sym_4640, Sum.elim_inl, aux_injective_lem_145.eq_iff, aux_iff_lem_1760,
    (Fintype.equivFin AuxStruct224).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem aux_lem_16536 : cardDef_51 := by
  intro ι J AuxStruct224 Kv _ _ _ σ tag val aux_sym_5952 ht aux_sym_6589
  obtain ⟨Θ, hΘ, e⟩ := aux_lem_17455 ι J AuxStruct224 Kv σ 0 Fin.elim0 tag val aux_sym_5952 ht aux_sym_6589
  refine aux_lem_18852 (aux_lem_33111 (aux_lem_20789 (aux_lem_10375 hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end aux_sym_4249.AuxNs385
