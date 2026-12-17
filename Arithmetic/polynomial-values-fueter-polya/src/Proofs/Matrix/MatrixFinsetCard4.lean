module

public import Proofs.Scheme.SchemeNormFinsetDefs
public import Proofs.Finset.FinsetCardSumLe7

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

lemma aux_lem_11228 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) : (aux_decl_160 nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma aux_iff_lem_743 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (st : AuxStruct50 J z) (f : aux_sym_6424) : aux_decl_160 nm st (.inl f) = 1 ↔ aux_sym_140 st f :=
  @aux_sym_9302 Val.aux_sym_209 _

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
  have e1 : ∀ c, aux_decl_458 (fun b => aux_decl_160 nm (st b)) (.inl c) = aux_sym_115 st c := fun c => by
    simp only [aux_decl_458, aux_sym_115, aux_iff_lem_743]; convert rfl; rfl
  have e2 : aux_decl_458 (fun b => aux_decl_160 nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [aux_decl_458, aux_iff_lem_743, aux_sym_140]
  have aux_sym_7858 : card aux_sym_9652 ≤ aux_decl_458 (fun b => aux_decl_160 nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(aux_lem_2991 _ _).ge_iff_eq, aux_decl_458, ← card_univ, card_filter_eq_iff]
    simp [aux_iff_lem_743, aux_sym_140]
  have aux_sym_755 : (∀ b, st b ≠ .inr none) → aux_sym_115 st 2 = 0 →
      aux_decl_458 (fun b => aux_decl_160 nm (st b)) (.inr true) ≤ aux_sym_115 st 0 + aux_sym_115 st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [aux_sym_115, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [aux_iff_lem_743, mem_filter, mem_univ, true_and, aux_sym_140, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := aux_lem_2991 fun b => aux_decl_160 nm (st b)
  have aux_sym_7933 := l (.inl 0); have l1 := l (.inl 1); have aux_sym_1247 := l (.inl 2)
  have aux_sym_2187 := l (.inr true); have aux_sym_3490 := l (.inr false)
  rw [e1] at aux_sym_7933 l1 aux_sym_1247
  rcases s with _ | _ | _ <;>
    simp only [AuxNs2245, aux_sym_9047, auxDef_6094, aux_sym_2572, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, aux_sym_7858, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := aux_sym_755 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, aux_sym_3490, h.1, aux_sym_2187⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, aux_sym_2187⟩⟩

lemma sum_prod_lem_3 (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (s : optionDef_97) (T : aux_sym_9652 → (aux_sym_6424 ⊕ AuxStruct196 → F) → aux_sym_7418)
    (hT : ∀ b c, (¬ ∃ st, aux_decl_160 nm st = c) → T b c = 0) :
    ∑ c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F, aux_sym_294 (AuxNs2245 κ s c) * ∏ b, T b (c b) =
      ∑ st : aux_sym_9652 → AuxStruct50 J z, aux_sym_294 (aux_sym_9047 κ s st) * ∏ b, T b (aux_decl_160 nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : aux_sym_9652 → AuxStruct50 J z) b => aux_decl_160 nm (st b))
    (fun a b h => funext fun i => aux_lem_11228 nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra aux_sym_8036
    have : ∀ b, ∃ st, aux_decl_160 nm st = c b := fun b => by
      by_contra h
      exact aux_sym_8036 (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [aux_eq_lem_4920 (aux_iff_lem_323 nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma card_le_lem_341 {w : ℕ} {act : (ι → F) → aux_sym_9652 → F} (ha : ∀ j, aux_sym_9419 (act · j)) (hw : card aux_sym_9652 < 2 ^ (w + 1))
    (lo hi : ℕ) : aux_sym_5976 (40 * (card aux_sym_9652 + 1) * (w + 1)) fun x =>
      aux_sym_294 (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card aux_sym_9652
  · refine (aux_lem_26413 (card_le_lem_399 (n := card aux_sym_9652 - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (card_le_lem_399 (n := min hi (card aux_sym_9652)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => aux_eq_lem_4920 ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases aux_sym_5877 (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : aux_sym_9652 → F, aux_sym_1771 (a · = 1) (card aux_sym_9652) = #{b | a b = 1} := fun a => by rw [card_eq_lem_85]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (aux_sym_8141 (aux_sym_9419.const 0) (aux_sym_9419.const 0) (aux_sym_9419.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => aux_eq_lem_4920 ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma card_lem_111 {w : ℕ} {c : (ι → F) → aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F} (hc : ∀ j k, aux_sym_9419 (c · j k)) (hw : card aux_sym_9652 < 2 ^ (w + 1))
    (s : optionDef_97) : aux_sym_5976 (200 * (card aux_sym_9652 + 1) * (w + 1)) fun x => aux_sym_294 (AuxNs2245 κ s (c x)) :=
  aux_lem_18852 (card_lem_107 fun f : aux_sym_6424 => card_le_lem_341 (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma eq_of_card_lem_34 {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.AuxNs346 j φ → ∀ t, aux_sym_5976 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let aux_sym_10991 : T → T → F := fun t => Pi.single t 1
  have hs : aux_sym_10991.Injective := fun t t' h => by
    by_contra aux_sym_8036
    simpa [aux_sym_10991, aux_sym_8036] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun aux_sym_10991 fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.AuxNs346 j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine aux_lem_33111 (aux_sym_5976.aux_sym_10417 hV (g := fun u => Sum.elim (aux_sym_10991 t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end aux_sym_4249.AuxNs385.AuxNs821
