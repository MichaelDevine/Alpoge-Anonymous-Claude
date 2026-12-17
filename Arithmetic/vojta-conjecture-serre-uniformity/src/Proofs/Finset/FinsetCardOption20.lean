module

public import Proofs.Finset.FinsetCardOptionEq2
public import Proofs.Finset.FinsetCardOptionIff4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5211
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a aux_sym_1352 : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a + 1)) (cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F)
variable {X Λ C T aux_sym_2924 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype aux_sym_2924] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → aux_sym_7815 l) → aux_sym_7418)

abbrev AuxNs5604 (aux_sym_2924 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := aux_sym_2924 × Fin (2 ^ (M - j))
def auxDef_5192 (v : X) : Bool → C ⊕ Λ → Prop := aux_sym_47 (st v) (op v)
def optionDef_52 (j : aux_sym_2924) (p : auxDef_9078 J M) : Option X := aux_sym_2516 γ (auxDef_5192 st op) (AuxNs5604 aux_sym_2924 J M) ⟨p.1, j, p.2⟩
def optionDef_75 (j : aux_sym_2924) (s : auxDef_3888 J M) : Option T :=
  (optionDef_52 γ st op j s.1).bind fun v => (aux_decl_87 (auxDef_5192 st op v true) s.2).bind (aux_sym_6774 (st v))
def optionDef_34 (cl : Option Λ ↪ (Fin J → F)) (j : aux_sym_2924) (y : aux_sym_567 J M γ aux_sym_1352 l (a + 1)) : F :=
  (optionDef_52 γ st op j y.1).elim 0 fun v => (aux_decl_87 (auxDef_5192 st op v y.2.1) y.2.2.1).elim 0 (aux_sym_7405 e cd (st v) (op v) cl) y.2.2.2
def auxDef_13073 (aux_sym_2924 : Type) [Fintype aux_sym_2924] (J M : ℕ) : Prop := ∀ v, ∃! p : aux_sym_2924 × auxDef_9078 J M, optionDef_52 γ st op p.1 p.2 = some v

variable {γ st op}

lemma card_eq_lem_36 (h : J ≤ M) (j : Fin (J + 1)) : card (AuxNs5604 aux_sym_2924 J M j) * 2 ^ j.1 = card aux_sym_2924 * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma of_card_sum_lem_4 (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + aux_decl_458 (auxDef_5192 st op v true)) + aux_decl_458 (auxDef_5192 st op v false)) ≤ card aux_sym_2924 * (2 ^ M * γ)) :
    auxDef_13073 γ st op aux_sym_2924 J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := eq_of_card_sum_lem (Pl := AuxNs5604 aux_sym_2924 J M) hγ h1
    (fun j => by rwa [← mul_assoc, card_eq_lem_36 hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma aux_le_lem_6643 {j : aux_sym_2924} {p : auxDef_9078 J M} {v : X} (h : optionDef_52 γ st op j p = some v) (b : Bool) :
    aux_decl_458 (auxDef_5192 st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := aux_le_lem_8811 h b

lemma aux_iff_lem_168 {j : aux_sym_2924} {s : auxDef_3888 J M} {t : T} : optionDef_75 γ st op j s = some t ↔ ∃ v i, optionDef_52 γ st op j s.1 = some v ∧
    aux_decl_87 (auxDef_5192 st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [optionDef_75, Option.bind_eq_some_iff, aux_sym_6774, Option.join_eq_some_iff]

lemma aux_eq_lem_6869 (h : auxDef_13073 γ st op aux_sym_2924 J M) {s s' : aux_sym_2924 × auxDef_3888 J M} {v : X} {i : C ⊕ Λ}
    (c : optionDef_52 γ st op s.1 s.2.1 = some v) (d : aux_decl_87 (auxDef_5192 st op v true) s.2.2 = some i)
    (c' : optionDef_52 γ st op s'.1 s'.2.1 = some v) (d' : aux_decl_87 (auxDef_5192 st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (aux_eq_lem_4342 d d')]

lemma aux_iff_lem_1972 (h : auxDef_13073 γ st op aux_sym_2924 J M) (t : T) :
    (∃ (j : aux_sym_2924) (s : auxDef_3888 J M), optionDef_75 γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := aux_iff_lem_168.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (aux_iff_lem_1188 (aux_le_lem_6643 hp true) (.inr i)).1 (by simp [auxDef_5192, aux_sym_47, aux_sym_6774, hi])
  exact ⟨j, ⟨p, s⟩, aux_iff_lem_168.2 ⟨v, i, hp, hs, hi⟩⟩

lemma aux_iff_lem_207 (h : auxDef_13073 γ st op aux_sym_2924 J M) (t : T) :
    (∀ (j : aux_sym_2924) (s : auxDef_3888 J M), optionDef_75 γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, aux_iff_lem_1972 h]

lemma aux_eq_lem_8274 (h : auxDef_13073 γ st op aux_sym_2924 J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : aux_sym_2924 × auxDef_3888 J M, optionDef_75 γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (aux_iff_lem_1972 h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, aux_sym_10146⟩ := aux_iff_lem_168.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := aux_iff_lem_168.1 hs'
  cases (hu (v, i) aux_sym_10146).trans (hu (v', i') d3).symm
  exact aux_eq_lem_6869 h d1 d2 c1 c2

lemma aux_le_lem_8997 (h : auxDef_13073 γ st op aux_sym_2924 J M) {A : Type} (S : A → T) :
    #{s : aux_sym_2924 × auxDef_3888 J M | ∃ t, optionDef_75 γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : aux_sym_2924 × auxDef_3888 J M) => optionDef_52 γ st op s.1 s.2.1 = some p.1 ∧
    aux_decl_87 (auxDef_5192 st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, aux_sym_10146⟩ := aux_iff_lem_168.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, aux_sym_10146⟩, c1, c2⟩
  · exact aux_eq_lem_6869 h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma aux_eq_lem_177 (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (aux_decl_287 (by omega)) (by cases b <;> simp [hγ]))))

def optionSumProdDef (st : X → Λ → Option (Option T)) (op : X → C → (Λ → aux_sym_7815 l) → aux_sym_7418) (x : T → aux_sym_7815 l) (v : X) : aux_sym_7418 :=
  ∑ w : Λ → aux_sym_7815 l, aux_sym_294 (∀ i, aux_sym_305 x (st v i) (w i)) * ∏ c, op v c w

lemma prod_of_option_lem_3 {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (aux_sym_9255 : ∀ v c, op v c = 1 ∨ 𝓜.aux_sym_6738 Λ (op v c)) (x : T → aux_sym_7815 l) (j : aux_sym_2924) :
    aux_sym_7342 e cd J M γ (Sum.elim (optionDef_34 e cd γ st op cl j) fun p => (optionDef_75 γ st op j p.1).elim 0 x p.2) =
      ∏ p : auxDef_9078 J M, (optionDef_52 γ st op j p).elim 1 (optionSumProdDef st op x) := by
  simp only [aux_sym_7342, Sum.elim_inl, Sum.elim_inr, optionDef_34, optionDef_75, aux_eq_lem_177 hγ _ true, aux_eq_lem_177 hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : optionDef_52 γ st op j p with _ | v
  · refine (sum_prod_of_option_lem_2 e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [aux_sym_47]) (by rintro (_ | _) <;> simp [aux_sym_47, aux_sym_6774]) (by simp)
      x).trans ?_
    simpa [aux_sym_305, funext_iff] using sum_eq_lem_921 (K := aux_sym_7418) (0 : Λ → aux_sym_7815 l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact sum_prod_of_option_lem_2 e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => aux_decl_87 (auxDef_5192 st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => aux_decl_87 (auxDef_5192 st op v true) s) hl hc h0 (aux_sym_9255 v) (aux_iff_lem_1188 (aux_le_lem_6643 hp false))
      (aux_iff_lem_1188 (aux_le_lem_6643 hp true)) (fun _ _ _ p q => Fin.ext (aux_eq_lem_4342 p q)) x

lemma prod_of_option_lem (h : auxDef_13073 γ st op aux_sym_2924 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (aux_sym_9255 : ∀ v c, op v c = 1 ∨ 𝓜.aux_sym_6738 Λ (op v c)) (x : T → aux_sym_7815 l) :
    ∏ j : aux_sym_2924, aux_sym_7342 e cd J M γ (Sum.elim (optionDef_34 e cd γ st op cl j) fun p => (optionDef_75 γ st op j p.1).elim 0 x p.2) =
      ∏ v, optionSumProdDef st op x v := by
  simp only [prod_of_option_lem_3 e cd hl hc h0 hγ aux_sym_9255]
  rw [← Fintype.prod_prod_type']
  exact prod_eq_of_option_lem_7 (fun q : aux_sym_2924 × auxDef_9078 J M => optionDef_52 γ st op q.1 q.2) _ fun v _ => h v

lemma sum_ne_lem_3 : ∑ v, aux_decl_458 (auxDef_5192 st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [aux_decl_458, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma sum_eq_lem_137 : ∑ v, aux_decl_458 (auxDef_5192 st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [aux_decl_458, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [auxDef_5192, aux_sym_47, aux_sym_6774, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma card_le_of_option_lem {aux_sym_5128 aux_sym_3127 : Type} [Fintype aux_sym_5128] {st : X → Λ → Option (Option (aux_sym_5128 ⊕ aux_sym_3127))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card aux_sym_5128 + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma card_sum_le_lem_19 {Z : ℕ} (hγ : 1 ≤ γ) (aux_sym_5944 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + aux_decl_458 (auxDef_5192 st op v true)) + aux_decl_458 (auxDef_5192 st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : aux_decl_458 (auxDef_5192 st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : aux_decl_458 (auxDef_5192 st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ aux_sym_5944]

end
end aux_sym_4249.AuxNs385.AuxNs5211
