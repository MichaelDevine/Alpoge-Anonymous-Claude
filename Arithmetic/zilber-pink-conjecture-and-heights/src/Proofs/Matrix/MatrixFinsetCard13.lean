module
public import Proofs.Scheme.SchemeFinsetCardDefs
public import Proofs.ZMod.ZmodFinsetCardLe13

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs821
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev aux_sym_6424 := Fin 3 ⊕ Bool
abbrev fail {AuxStruct196 : Type} : aux_sym_6424 ⊕ AuxStruct196 := .inl (.inr true)

variable {J z κ : ℕ} {aux_sym_9652 AuxStruct196 : Type} [Fintype aux_sym_9652] [Fintype AuxStruct196]

def aux_sym_140 (st : AuxStruct50 J z) (f : aux_sym_6424) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def aux_decl_160 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (st : AuxStruct50 J z) : aux_sym_6424 ⊕ AuxStruct196 → F := Sum.elim (fun f => aux_sym_294 (aux_sym_140 st f)) (nm st)

lemma aux_lem_11228 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) : (aux_decl_160 nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma aux_iff_lem_743 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (st : AuxStruct50 J z) (f : aux_sym_6424) : aux_decl_160 nm st (.inl f) = 1 ↔ aux_sym_140 st f := @aux_sym_9302 Val.aux_sym_209 _

def aux_decl_458 (c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F) (f : aux_sym_6424) : ℕ := #{b | c b (.inl f) = 1}
def auxDef_6094 (κ m : ℕ) (s : optionDef_97) (f : aux_sym_6424) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def aux_sym_2572 (κ m : ℕ) (s : optionDef_97) (f : aux_sym_6424) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def AuxNs2245 (κ : ℕ) (s : optionDef_97) (c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F) : Prop :=
  ∀ f, auxDef_6094 κ (card aux_sym_9652) s f ≤ aux_decl_458 c f ∧ aux_decl_458 c f ≤ aux_sym_2572 κ (card aux_sym_9652) s f

lemma AuxNs2245.aux_le_lem_1365 {c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F} (h : AuxNs2245 κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma aux_lem_2991 (c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F) (f : aux_sym_6424) : aux_decl_458 c f ≤ card aux_sym_9652 := card_le_univ _

lemma aux_iff_lem_323 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (s : optionDef_97) (st : aux_sym_9652 → AuxStruct50 J z) :
    AuxNs2245 κ s (fun b => aux_decl_160 nm (st b)) ↔ aux_sym_9047 κ s st := by
  have hc (f : aux_sym_6424) : aux_decl_458 (fun b => aux_decl_160 nm (st b)) f = #{b | aux_sym_140 (st b) f} := by simp only [aux_decl_458, aux_iff_lem_743]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card aux_sym_9652 ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card aux_sym_9652 := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card aux_sym_9652 := card_le_univ _
  have hd (c : Fin 3) : aux_sym_115 st c ≤ card aux_sym_9652 := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → aux_sym_115 st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ aux_sym_115 st 0 + aux_sym_115 st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [aux_sym_115, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | aux_sym_140 (st b) (.inl c)} = aux_sym_115 st c := by
    unfold aux_sym_115; congr 1; ext; simp [aux_sym_140]
  have e1 : #{b | aux_sym_140 (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [aux_sym_140]
  have e2 : #{b | aux_sym_140 (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [aux_sym_140]
  rcases s with _ | _ | _ <;>
    simp only [AuxNs2245, aux_sym_9047, auxDef_6094, aux_sym_2572, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma sum_prod_lem_3 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (s : optionDef_97) (T : aux_sym_9652 → (aux_sym_6424 ⊕ AuxStruct196 → F) → aux_sym_7418)
    (hT : ∀ b c, (¬ ∃ st, aux_decl_160 nm st = c) → T b c = 0) :
    ∑ c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F, aux_sym_294 (AuxNs2245 κ s c) * ∏ b, T b (c b) =
      ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 (aux_sym_9047 κ s st) * ∏ b, T b (aux_decl_160 nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => aux_decl_160 nm (st b))
    (fun _ _ h => funext fun b => aux_lem_11228 nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [aux_iff_lem_323]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, aux_decl_160 nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma card_le_lem_341 {w : ℕ} {act : (ι → F) → aux_sym_9652 → F} (ha : ∀ j, aux_sym_9419 (act · j)) (hw : card aux_sym_9652 < 2 ^ (w + 1))
    (lo hi : ℕ) : aux_sym_5976 (40 * (card aux_sym_9652 + 1) * (w + 1)) fun x =>
      aux_sym_294 (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card aux_sym_9652
  · have hn (j : aux_sym_9652) : aux_sym_9419 fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := card_le_lem_399 hn hw (n := card aux_sym_9652 - lo) (by omega)
    have h2 := card_le_lem_399 ha hw (n := min hi (card aux_sym_9652)) (by omega)
    refine aux_lem_33111 (aux_lem_18852 (aux_lem_26413 h1 h2) (le_of_eq (by ring))) fun x => aux_eq_lem_4920 ?_
    have aux_sym_5336 : aux_sym_1771 (fun b => act x b = 1) (card aux_sym_9652) = #{b | act x b = 1} := by
      rw [card_eq_lem_85]; congr
    have aux_sym_5555 : aux_sym_1771 (fun b => act x b + 1 = 1) (card aux_sym_9652) = #{b | ¬ act x b = 1} := by
      rw [card_eq_lem_85]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases aux_sym_5877 (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : aux_sym_9419 fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine aux_lem_33111 (aux_lem_18852 (aux_sym_8141 hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => aux_eq_lem_4920 ?_
    have : #{b | act x b = 1} ≤ card aux_sym_9652 := card_le_univ _
    simp only [iff_false]
    omega

lemma card_lem_111 {w : ℕ} {c : (ι → F) → aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F} (hc : ∀ j k, aux_sym_9419 (c · j k)) (hw : card aux_sym_9652 < 2 ^ (w + 1))
    (s : optionDef_97) : aux_sym_5976 (200 * (card aux_sym_9652 + 1) * (w + 1)) fun x => aux_sym_294 (AuxNs2245 κ s (c x)) :=
  aux_lem_18852 (card_lem_107 fun f => card_le_lem_341 (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (auxDef_6094 κ (card aux_sym_9652) s f) (aux_sym_2572 κ (card aux_sym_9652) s f))
    (le_of_eq (by simp only [aux_sym_6424, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma eq_of_card_lem_34 {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.AuxNs346 j φ → ∀ t, aux_sym_5976 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let aux_sym_10991 : T → T → F := fun t t' => aux_sym_294 (t' = t)
  have hs : aux_sym_10991.Injective := fun t t' h => by
    have := congrFun h t
    simp only [aux_sym_10991, aux_eq_lem_2840 rfl] at this
    exact (@aux_sym_9302 Val.aux_sym_209 _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun aux_sym_10991 (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, aux_sym_8738, aux_sym_6589, hφ⟩ t => ?_⟩
  have hh : V.AuxNs346 j ψ' := ⟨tb, e.trans aux_sym_8738, aux_sym_6589, hφ⟩
  have hg (k : T ⊕ A) : aux_sym_9419 fun u : A → F => Sum.elim (aux_sym_10991 t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => aux_sym_10991 t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine aux_lem_33111 (aux_sym_5976.aux_sym_10417 hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end aux_sym_4249.AuxNs385.AuxNs821
