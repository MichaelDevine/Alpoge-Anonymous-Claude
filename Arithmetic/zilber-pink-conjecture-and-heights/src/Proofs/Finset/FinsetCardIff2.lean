module
public import Proofs.Finset.ExpFinsetCardLe5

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
    obtain ⟨n, fn, aux_sym_5630, aux_sym_1009, aux_sym_7789, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 aux_sym_5630 with rfl | rfl
    · exact absurd rfl aux_sym_1009
    · exact aux_sym_7789
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, aux_sym_6886, aux_sym_4713⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, aux_sym_6886, rfl⟩, (ht i (σ i) hi hs aux_sym_6886.symm).2 (Or.inr rfl), aux_sym_4713, H i hi,
      ?_⟩
    intro m aux_sym_4243 e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 aux_sym_4243
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma aux_iff_lem_2062 (p : I → G) (aux_sym_5702 : I → A) (aux_sym_1352 : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ aux_sym_5702 i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ aux_sym_1352 i = n)
    (ht : ∀ i, ac i → tb (p i) (aux_sym_1352 i) = ta (p i) (aux_sym_5702 i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (aux_sym_5702 i) = ta (p j) (aux_sym_5702 j) → i = j) :
    (∀ g, auxDef_5885 (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (aux_sym_5702 i) = vb (p i) (aux_sym_1352 i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (aux_sym_5702 i) = ta (p i) (aux_sym_5702 j) ↔ j = i) :=
    fun i j hi' hj h_step_47063 => ⟨fun e => (hi i j hi' hj h_step_47063 (by rw [← h_step_47063]; exact e)).symm, by rintro rfl; rfl⟩
  have h_step_8580 : ∀ i j, ac j → p i = p j → tb (p i) (aux_sym_1352 j) = ta (p i) (aux_sym_5702 j) := fun i j hj h_step_47063 => by
    rw [h_step_47063]; exact ht j hj
  refine (aux_iff_lem_1995 (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map aux_sym_5702 aux_sym_1352)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (aux_sym_8154 := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (aux_sym_2124 := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj h_step_47063 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj h_step_47063 ⊢
    · exact key i j hi' hj h_step_47063
    · rw [h_step_8580 i j hj h_step_47063]; exact key i j hi' hj h_step_47063
    · rw [h_step_8580 i i hi' rfl]; exact key i j hi' hj h_step_47063
    · rw [h_step_8580 i i hi' rfl, h_step_8580 i j hj h_step_47063]; exact key i j hi' hj h_step_47063
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end aux_sym_4418

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def aux_sym_192 (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma aux_lem_6367 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : aux_sym_192 ac ν v (ν i) = v i := by
  unfold aux_sym_192
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma aux_eq_zero_lem_1471 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : aux_sym_192 ac ν v s = 0 := by
  simp [aux_sym_192, h]
lemma aux_lem_25298 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = aux_sym_192 ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => aux_lem_6367 hν hi, fun s hs => aux_eq_zero_lem_1471 hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, aux_lem_6367 hν hi]
    · rw [h2 s hs, aux_eq_zero_lem_1471 hs]
lemma aux_iff_lem_124 {R : Type} {v : I → R → F} {r : R} (aux_sym_6589 : ∀ i, v i r = 1) (s : S) :
    aux_sym_192 ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold aux_sym_192; split_ifs with hs <;> simp [aux_sym_6589, hs]
end mv

section aux_sym_8561
variable {J AuxStruct224 Kv L : Type} {c : J → Bool ⊕ AuxStruct224 → F} {i j : J}

abbrev AuxStruct247 (c : J → Bool ⊕ AuxStruct224 → F) (i : J) : Prop := c i (.inl true) = 1
abbrev aux_sym_957 (c : J → Bool ⊕ AuxStruct224 → F) (i : J) : F := c i (.inl false)
def aux_decl_364 (c : J → Bool ⊕ AuxStruct224 → F) : J → J := (aux_decl_130 c).choose
def aux_decl_142 (c : J → Bool ⊕ AuxStruct224 → F) (i : J) : J := if aux_sym_957 c i = 0 then i else aux_decl_364 c i
def lead [Zero L] (c : J → Bool ⊕ AuxStruct224 → F) (aux_sym_5829 : J → L) (i : J) : L := if AuxStruct247 c i then aux_sym_5829 (aux_decl_142 c i) else 0

private lemma aux_sym_6420 {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma aux_lem_16077 (h : aux_sym_1152 c) : AuxNs262 c (aux_decl_364 c) := (aux_decl_130 c).choose_spec h
lemma aux_eq_lem_11989 (h : aux_sym_1152 c) (i : J) : aux_decl_364 c (aux_decl_364 c i) = i := ((aux_lem_16077 h) i).1
lemma aux_iff_lem_1722 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : auxDef_73 c i j ↔ j = i ∨ j = aux_decl_364 c i := (((aux_lem_16077 h) i).2.2 a).2 j
lemma aux_lem_22764 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : auxDef_73 c i (aux_decl_364 c i) := (aux_iff_lem_1722 h a).2 (Or.inr rfl)
lemma aux_lem_5897 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : AuxStruct247 c (aux_decl_364 c i) := (aux_lem_22764 h a).2.1
lemma aux_ne_lem_66 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : aux_sym_957 c i ≠ aux_sym_957 c (aux_decl_364 c i) := (((aux_lem_16077 h) i).2.2 a).1
lemma aux_sym_1721 (i : J) : aux_decl_142 c i = i ∨ aux_decl_142 c i = aux_decl_364 c i := by
  unfold aux_decl_142; split_ifs <;> simp
lemma aux_lem_12654 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : AuxStruct247 c (aux_decl_142 c i) := by
  rcases aux_sym_1721 (c := c) i with e | e <;> rw [e]; exacts [a, aux_lem_5897 h a]
lemma aux_eq_zero_lem_1080 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : aux_sym_957 c (aux_decl_142 c i) = 0 := by
  unfold aux_decl_142; split_ifs with h0; exacts [h0, aux_sym_6420 h0 (aux_ne_lem_66 h a)]
lemma aux_sym_3889 (h : aux_sym_1152 c) (a : AuxStruct247 c i) : aux_decl_142 c (aux_decl_364 c i) = aux_decl_142 c i := by
  have r := aux_ne_lem_66 h a
  unfold aux_decl_142
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact aux_eq_lem_11989 h i
  · exact absurd (aux_sym_6420 h2 r) h1
lemma aux_eq_lem_5894 (h : aux_sym_1152 c) (e : aux_decl_142 c i = aux_decl_142 c j) : j = i ∨ j = aux_decl_364 c i := by
  rcases aux_sym_1721 (c := c) i with aux_sym_1143 | aux_sym_1143 <;> rcases aux_sym_1721 (c := c) j with aux_sym_7117 | aux_sym_7117 <;>
    rw [aux_sym_1143, aux_sym_7117] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, aux_eq_lem_11989 h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← aux_eq_lem_11989 h i, e, aux_eq_lem_11989 h])

lemma aux_iff_lem_933 {V : Type} (w : J → V) : auxDef_5885 (AuxStruct247 c) (aux_sym_957 c) (fun j k => c j (.inr k)) w ↔
    aux_sym_1152 c ∧ ∀ i, AuxStruct247 c i → w i = w (aux_decl_364 c i) := by
  by_cases h : aux_sym_1152 c
  · rw [aux_iff_lem_1707 (aux_sym_8154 := aux_sym_957 c) (tg := fun j k => c j (.inr k)) (aux_decl_364 c)
      fun i a => ⟨aux_lem_5897 h a, aux_ne_lem_66 h a, fun k aux_sym_1197 => ?_⟩]
    · simp [h]
    · rw [← aux_iff_lem_1722 h a, auxDef_73, funext_iff]
      exact ⟨fun e => ⟨a, aux_sym_1197, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, aux_sym_10368, aux_sym_2646, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, aux_sym_10368, congrFun aux_sym_2646⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma aux_eq_lem_14350 (x : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) : aux_sym_7730 x = aux_sym_294 (aux_sym_1152 (fun j k => x (j, .inl k)) ∧
    ∀ i, AuxStruct247 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (aux_decl_364 (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [aux_lem_780]
  exact aux_eq_lem_4920 (aux_iff_lem_933 (c := fun j k => x (j, .inl k)) _)

lemma aux_iff_lem_1658 {G X AuxStruct196 V : Type} [Zero L] (h : aux_sym_1152 c) (p : J → G) (k : J → AuxStruct196) (aux_sym_5829 : J → L) {fb : G → F × AuxStruct196 → F}
    {ta : G → X → L} {tb : G → F × AuxStruct196 → L} {va : G → X → V} {vb : G → F × AuxStruct196 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, AuxStruct247 c i ∧ p i = g ∧ (aux_sym_957 c i, k i) = n)
    (hp : ∀ i, AuxStruct247 c i → p (aux_decl_364 c i) = p i) (ht : ∀ i, AuxStruct247 c i → tb (p i) (aux_sym_957 c i, k i) = lead c aux_sym_5829 i)
    (hi : ∀ i j, AuxStruct247 c i → AuxStruct247 c j → p i = p j → aux_sym_957 c i = aux_sym_957 c j → aux_sym_5829 i = aux_sym_5829 j → i = j) :
    (∀ g, auxDef_5885 (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, AuxStruct247 c i → vb (p i) (aux_sym_957 c i, k i) = vb (p (aux_decl_364 c i)) (aux_sym_957 c (aux_decl_364 c i), k (aux_decl_364 c i)) := by
  have h_step_12088 : ∀ i, AuxStruct247 c i → p (aux_decl_142 c i) = p i := fun i a => by
    rcases aux_sym_1721 (c := c) i with e | e <;> rw [e]
    exact hp i a
  have h_step_8580 : ∀ i j, AuxStruct247 c j → p i = p j → tb (p i) (aux_sym_957 c j, k j) = aux_sym_5829 (aux_decl_142 c j) := fun i j aux_sym_10368 h_step_47063 => by
    rw [h_step_47063, ht j aux_sym_10368]
    simp [lead, aux_sym_10368]
  refine (aux_iff_lem_1995 (ac := AuxStruct247 c) (aux_decl_364 c) p (fun i => Sum.inr (aux_sym_957 c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (aux_sym_8154 := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (aux_sym_2124 := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨aux_lem_5897 h a, hp i a, by simpa using aux_ne_lem_66 h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a aux_sym_10368 h_step_47063
    simp only [Sum.elim_inr]
    rw [h_step_8580 i i a rfl, h_step_8580 i j aux_sym_10368 h_step_47063]
    constructor
    · intro e
      refine aux_eq_lem_5894 h (hi _ _ (aux_lem_12654 h a) (aux_lem_12654 h aux_sym_10368) ?_ ((aux_eq_zero_lem_1080 h a).trans (aux_eq_zero_lem_1080 h aux_sym_10368).symm) e)
      rw [h_step_12088 i a, h_step_12088 j aux_sym_10368, h_step_47063]
    · rintro (rfl | rfl); exacts [rfl, congrArg aux_sym_5829 (aux_sym_3889 h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end aux_sym_8561

end
end aux_sym_4249.AuxNs385.AuxNs1120
