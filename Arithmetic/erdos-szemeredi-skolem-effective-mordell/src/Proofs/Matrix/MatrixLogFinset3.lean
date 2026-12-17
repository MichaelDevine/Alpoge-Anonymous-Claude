module

public import Proofs.Finset.FinsetCardSum35
public import Foundations.ZMod.ZmodList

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
lemma aux_iff_lem_906 {u v : Fin n ⊕ K → F} : aux_decl_368 u = aux_decl_368 v ↔ u = v :=
  ⟨fun h => by simpa [aux_decl_368] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma aux_eq_zero_lem_1371 {u} (l : zmodDef u × Fin u) (it : zmodDef u → Fin n ⊕ K → F)
    (h : ∀ p, aux_sym_4640 (it p) = aux_sym_4640 (it (p + l.1)) → it p = it (p + l.1)) :
    auxDef_1534 l (fun p => aux_decl_368 (it p)) = fun p => aux_decl_368 (aux_sym_8905 (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [auxDef_1534, aux_sym_8905]
  rcases lt_trichotomy (aux_sym_4640 (it p)) (aux_sym_4640 (it (p + l.1))) with k | k | k
  · have : aux_decl_368 (it p) ≤ aux_decl_368 (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : aux_decl_368 (it (p + l.1)) ≤ aux_decl_368 (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ aux_sym_4640 (it p) < aux_sym_4640 (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma aux_iff_lem_858 {a : F} {p : Prop} : a = aux_sym_294 p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, aux_eq_lem_3674]⟩

lemma card_eq_zero_lem_2 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : aux_sym_9419 b) (hu : ∀ k, aux_sym_9419 (u · k))
    (aux_sym_6589 : ∀ k, aux_sym_9419 (v · k)) (ho : ∀ k, aux_sym_9419 (o · k)) : aux_sym_5976 (13 * (n + card K + 1)) fun x =>
      aux_sym_294 ((aux_sym_4640 (u x) = aux_sym_4640 (v x) → u x = v x) ∧ o x = aux_sym_8905 (b x = 0) (u x) (v x)) := by
  have w : ∀ t, aux_sym_9419 fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have c := fun (c : F) t => AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 n (fun i => (hu (.inl i)).aux_sym_9758 Sum.inl)
    (fun i => (aux_sym_6589 (.inl i)).aux_sym_9758 Sum.inl) (aux_sym_9419.const c) (w t)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (c 0 0) (aux_lem_26413 (c 1 1) (aux_lem_26413
    (aux_sym_8141 (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (aux_sym_8141 (w 0) (hb.aux_sym_9758 Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (card_lem_107 fun k => aux_lem_26413
      (aux_sym_8141 (w 2) ((hu k).aux_sym_9758 Sum.inl) ((aux_sym_6589 k).aux_sym_9758 Sum.inl) fun a b c => a = 1 → b = c) (aux_lem_26413
      (aux_sym_8141 (w 3) ((ho k).aux_sym_9758 Sum.inl) ((hu k).aux_sym_9758 Sum.inl) fun a b c => a = 1 → b = c)
      (aux_sym_8141 (w 3) ((ho k).aux_sym_9758 Sum.inl) ((aux_sym_6589 k).aux_sym_9758 Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![aux_sym_294 (aux_sym_4640 (u x) < aux_sym_4640 (v x)), aux_sym_294 (aux_sym_4640 (u x) ≤ aux_sym_4640 (v x)), aux_sym_294 (aux_sym_4640 (u x) = aux_sym_4640 (v x)),
      aux_sym_294 (b x = 0 ↔ aux_sym_4640 (u x) < aux_sym_4640 (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, aux_sym_8905]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, aux_iff_lem_858, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ aux_sym_4640 (u x) < aux_sym_4640 (v x)) ∧ (_ ↔ aux_sym_4640 (u x) < aux_sym_4640 (v x) ∨ aux_sym_4640 (u x) = aux_sym_4640 (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize aux_sym_4640 (u x) = A, aux_sym_4640 (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma card_eq_of_list_lem {T σ : ℕ} (ly : List (zmodDef (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → zmodDef σ → Fin n ⊕ K → F), (∀ q k, aux_sym_9419 (it · q k)) → ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418,
    AuxNs5964 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = aux_sym_294 (AuxNs184 (fun a => (ofLex a).1) ly fun p =>
        aux_decl_368 (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, aux_sym_8938.loc aux_lem_2250, fun x _ => by simp [AuxNs184]⟩
  | cons l aux_sym_2767 ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (zmodDef σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => aux_sym_9419.aux_sym_353 _
    let a : zmodDef T := fun i => l.1 (i.castAdd σ)
    let a' : zmodDef σ := fun i => l.1 (i.natAdd T)
    have z : aux_sym_9419 fun x : zmodDef T × (ι ⊕ Option (zmodDef σ × (Fin n ⊕ K))) → F => x (0, .inr none) := aux_sym_9419.aux_sym_353 _
    refine ⟨_, aux_lem_11290 (sum_lem_71 (aux_lem_7235 (aux_lem_20457 (aux_lem_26413 (aux_sym_8141 z z z fun a _ _ => a = 0)
      (card_lem_107 fun q : zmodDef σ => card_eq_zero_lem_2 (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).aux_sym_9758 fun i => (0, .inl i)) (fun k => (hi (q + a') k).aux_sym_9758 fun i => (a, .inl i))
      fun k => aux_sym_9419.aux_sym_353 (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [aux_sym_9419.aux_sym_353 _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : zmodDef T → Option (zmodDef σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_eq_lem_128, aux_eq_lem_2442, add_zero, Sum.elim_inl, Sum.elim_inr, hx, AuxNs184, aux_iff_lem_906]
    have ap : ∀ p : zmodDef (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine AuxNs385.ZmodFinsetNs5.sum_eq_lem_914 (fun g o => o.elim 0 fun o =>
      aux_sym_8905 (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨aux_sym_5336, aux_sym_5555⟩ => ?_, fun ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => ?_⟩
    · have aux_sym_3657 := fun p : zmodDef (T + σ) => (aux_sym_5336 fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (aux_sym_3657 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(aux_sym_5336 g).1, congrFun ((aux_sym_5336 g).2 q).2 k]
      · rw [aux_eq_zero_lem_1371 l _ fun p => (aux_sym_3657 p).1]
        convert aux_sym_5555 using 3 with p
        rw [(aux_sym_3657 p).2, ap]; rfl
    · subst aux_sym_5336
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := aux_sym_5555 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [aux_eq_zero_lem_1371 l _ aux_sym_5555] at aux_sym_3657
        convert aux_sym_3657 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem aux_lem_17455 : cardDef_97 := fun ι J AuxStruct224 Kv _ _ _ σ T ad tag val aux_sym_5952 ht aux_sym_6589 => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, aux_sym_8938.loc aux_lem_2250, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow aux_sym_5952, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ zmodDef τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : zmodDef τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := AuxNs1204.aux_lem_6369 (T + τ)
  let q := (Fintype.equivFin AuxStruct224).symm
  obtain ⟨Θ, aux_sym_5336, aux_sym_5555⟩ := card_eq_of_list_lem ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, aux_sym_6589 _ _])
  refine ⟨Θ, aux_sym_8938.mono aux_sym_5336 ?_, fun x hx => (aux_sym_5555 x hx).trans (aux_eq_lem_4920 ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card AuxStruct224 + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card AuxStruct224 + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [aux_iff_lem_906]
  simp only [aux_decl_368, ofLex_toLex, aux_sym_4640, Sum.elim_inl, Comp.aux_injective_lem_145.eq_iff, hd.forall]
  have : ∀ u v : AuxStruct224 → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem aux_lem_16536 : cardDef_51 := fun ι J AuxStruct224 Kv _ _ _ σ tag val aux_sym_5952 ht aux_sym_6589 => by
  obtain ⟨Θ, h1, h2⟩ := aux_lem_17455 ι J AuxStruct224 Kv σ 0 nofun tag val aux_sym_5952 ht aux_sym_6589
  refine aux_lem_33111 (aux_lem_18852 (aux_lem_20789 (aux_lem_10375 h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end aux_sym_4249.AuxNs385
