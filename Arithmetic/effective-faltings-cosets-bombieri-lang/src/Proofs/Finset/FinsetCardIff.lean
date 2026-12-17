module

public import Proofs.Matrix.MatrixExpFinsetLe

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

section aux_sym_4418
variable {I G N A B T V : Type} {ac : I → Prop}

lemma aux_iff_lem_1995 (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {aux_sym_8154 : G → N → F} {tg : G → N → T}
    {aux_sym_2124 : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ aux_sym_8154 (p i) (k i) ≠ aux_sym_8154 (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, auxDef_5885 (fa g) (aux_sym_8154 g) (tg g) (aux_sym_2124 g)) ↔ ∀ i, ac i → aux_sym_2124 (p i) (k i) = aux_sym_2124 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, aux_sym_7098⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), aux_sym_7098, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma aux_iff_lem_2062 (p : I → G) (aux_sym_5702 : I → A) (aux_sym_1352 : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ aux_sym_5702 i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ aux_sym_1352 i = n)
    (ht : ∀ i, ac i → tb (p i) (aux_sym_1352 i) = ta (p i) (aux_sym_5702 i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (aux_sym_5702 i) = ta (p j) (aux_sym_5702 j) → i = j) :
    (∀ g, auxDef_5885 (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (aux_sym_5702 i) = vb (p i) (aux_sym_1352 i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (aux_sym_5702 i) = ta (p j) (aux_sym_5702 j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (aux_iff_lem_1995 (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map aux_sym_5702 aux_sym_1352) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have aux_sym_1530 := ht i a <;> have aux_sym_2646 := ht j b <;>
      simp only [← e] at t aux_sym_2646 <;> simp [t, aux_sym_1530, aux_sym_2646]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end aux_sym_4418

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def aux_sym_192 (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma aux_lem_6367 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : aux_sym_192 ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [aux_sym_192, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma aux_eq_zero_lem_1471 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : aux_sym_192 ac ν v s = 0 := dite_eq_right h
lemma aux_lem_25298 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = aux_sym_192 ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => aux_lem_6367 hν, fun s => aux_eq_zero_lem_1471⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [aux_lem_6367 hν a, h.1 i a]
    · rw [aux_eq_zero_lem_1471 e, h.2 s e]
lemma aux_iff_lem_124 {R : Type} {v : I → R → F} {r : R} (aux_sym_6589 : ∀ i, v i r = 1) (s : S) :
    aux_sym_192 ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold aux_sym_192
  split_ifs with h <;> simp [h, aux_sym_6589]
end mv

section aux_sym_8561
variable {J AuxStruct224 Kv L : Type} {c : J → Bool ⊕ AuxStruct224 → F} {i j : J}

abbrev AuxStruct247 (c : J → Bool ⊕ AuxStruct224 → F) (i : J) : Prop := c i (.inl true) = 1
abbrev aux_sym_957 (c : J → Bool ⊕ AuxStruct224 → F) (i : J) : F := c i (.inl false)
def aux_decl_364 (c : J → Bool ⊕ AuxStruct224 → F) : J → J := (aux_decl_130 c).choose
def aux_decl_142 (c : J → Bool ⊕ AuxStruct224 → F) (i : J) : J := if aux_sym_957 c i = 0 then i else aux_decl_364 c i
def lead [Zero L] (c : J → Bool ⊕ AuxStruct224 → F) (aux_sym_5829 : J → L) (i : J) : L := if AuxStruct247 c i then aux_sym_5829 (aux_decl_142 c i) else 0

lemma aux_lem_16077 (h : aux_sym_1152 c) : AuxNs262 c (aux_decl_364 c) := (aux_decl_130 c).choose_spec h
lemma aux_eq_lem_11989 (h : aux_sym_1152 c) (i : J) : aux_decl_364 c (aux_decl_364 c i) = i := (aux_lem_16077 h i).1
lemma aux_iff_lem_1722 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : auxDef_73 c i j ↔ j = i ∨ j = aux_decl_364 c i := (((aux_lem_16077 h) i).2.2 a).2 j
lemma aux_lem_22764 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : auxDef_73 c i (aux_decl_364 c i) := (aux_iff_lem_1722 h a).2 (.inr rfl)
lemma aux_lem_5897 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : AuxStruct247 c (aux_decl_364 c i) := (aux_lem_22764 h a).2.1
lemma aux_ne_lem_66 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : aux_sym_957 c i ≠ aux_sym_957 c (aux_decl_364 c i) := (((aux_lem_16077 h) i).2.2 a).1
lemma aux_sym_1721 (i : J) : aux_decl_142 c i = i ∨ aux_decl_142 c i = aux_decl_364 c i := by
  unfold aux_decl_142
  split_ifs <;> simp
lemma aux_lem_12654 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : AuxStruct247 c (aux_decl_142 c i) := by
  rcases aux_sym_1721 (c := c) i with e | e <;> rw [e]
  exacts [a, aux_lem_5897 h a]
lemma aux_eq_zero_lem_1080 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : aux_sym_957 c (aux_decl_142 c i) = 0 := by
  have := aux_ne_lem_66 h a
  unfold aux_decl_142
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma aux_sym_3889 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : aux_decl_142 c (aux_decl_364 c i) = aux_decl_142 c i := by
  have := aux_ne_lem_66 h a
  unfold aux_decl_142
  rw [aux_eq_lem_11989 h]
  by_cases r : aux_sym_957 c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma aux_eq_lem_5894 (h : aux_sym_1152 c) (e : aux_decl_142 c i = aux_decl_142 c j) : j = i ∨ j = aux_decl_364 c i := by
  rcases aux_sym_1721 (c := c) i with a | a <;> rcases aux_sym_1721 (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, aux_eq_lem_11989 h])
  · exact .inr e.symm
  · exact .inl (by rw [← aux_eq_lem_11989 h j, ← e, aux_eq_lem_11989 h])

lemma aux_iff_lem_933 {V : Type} (w : J → V) : auxDef_5885 (AuxStruct247 c) (aux_sym_957 c) (fun j k => c j (.inr k)) w ↔
    aux_sym_1152 c ∧ ∀ i, AuxStruct247 c i → w i = w (aux_decl_364 c i) := by
  by_cases h : aux_sym_1152 c
  · simp only [h, true_and]
    refine aux_iff_lem_1707 (aux_decl_364 c) fun i a => ⟨aux_lem_5897 h a, aux_ne_lem_66 h a, fun k b => ?_⟩
    rw [← aux_iff_lem_1722 h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma aux_eq_lem_14350 (x : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : aux_sym_7730 x = aux_sym_294 (aux_sym_1152 (fun j k => x (j, .inl k)) ∧
    ∀ i, AuxStruct247 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (aux_decl_364 (fun j k => x (j, .inl k)) i, .inr k)) :=
  (aux_lem_780 x).trans (aux_eq_lem_4920 (aux_iff_lem_933 (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma aux_iff_lem_1658 {G X AuxStruct196 V : Type} [Zero L] (h : aux_sym_1152 c) (p : J → G) (k : J → AuxStruct196) (aux_sym_5829 : J → L) {fb : G → F × AuxStruct196 → F}
    {ta : G → X → L} {tb : G → F × AuxStruct196 → L} {va : G → X → V} {vb : G → F × AuxStruct196 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, AuxStruct247 c i ∧ p i = g ∧ (aux_sym_957 c i, k i) = n)
    (hp : ∀ i, AuxStruct247 c i → p (aux_decl_364 c i) = p i) (ht : ∀ i, AuxStruct247 c i → tb (p i) (aux_sym_957 c i, k i) = lead c aux_sym_5829 i)
    (hi : ∀ i j, AuxStruct247 c i → AuxStruct247 c j → p i = p j → aux_sym_957 c i = aux_sym_957 c j → aux_sym_5829 i = aux_sym_5829 j → i = j) :
    (∀ g, auxDef_5885 (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, AuxStruct247 c i → vb (p i) (aux_sym_957 c i, k i) = vb (p (aux_decl_364 c i)) (aux_sym_957 c (aux_decl_364 c i), k (aux_decl_364 c i)) := by
  have pl : ∀ i, AuxStruct247 c i → p (aux_decl_142 c i) = p i := fun i a => by
    rcases aux_sym_1721 (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (aux_iff_lem_1995 (aux_decl_364 c) p (fun i => .inr (aux_sym_957 c i, k i)) ?_ (fun i a => ⟨aux_lem_5897 h a, hp i a, aux_ne_lem_66 h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have aux_sym_2646 := ht j b
    rw [← e] at aux_sym_2646
    simp only [Sum.elim_inr, ht i a, aux_sym_2646, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => aux_eq_lem_5894 h (hi _ _ (aux_lem_12654 h a) (aux_lem_12654 h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [aux_eq_zero_lem_1080 h a, aux_eq_zero_lem_1080 h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [aux_sym_3889 h a]]
end aux_sym_8561

end
end aux_sym_4249.AuxNs385.AuxNs1120
