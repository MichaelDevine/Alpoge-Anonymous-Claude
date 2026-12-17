module

public import Proofs.Finset.FinsetCardSum25

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev aux_sym_5734 (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev aux_sym_2821 (x : ℕ) := Bool × Fin (x + 2)
abbrev aux_sym_7954 (x : ℕ) := aux_sym_5734 x ⊕ aux_sym_2821 x
abbrev aux_sym_604 (x w : ℕ) := aux_sym_7954 x ⊕ aux_sym_5734 x × Fin w
abbrev AuxNs4452 (x w : ℕ) := Bool → (aux_sym_604 x w ⊕ (aux_sym_5109 x w ⊕ AuxStruct242 x w) ⊕ Bool × aux_sym_5109 x w → F) → aux_sym_7418
abbrev aux_sym_5465 (J T : Type) (x w : ℕ) := (J × auxDef_6292 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev auxDef_8004 (J AuxStruct224 T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ AuxStruct224) ⊕ J × aux_sym_5109 c w) ⊕ aux_sym_5465 J T x w → F) → aux_sym_7418

variable {x w : ℕ} {J AuxStruct224 T L : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T] [Fintype L]
  (A : AuxNs4452 x w) (aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w) (aux_sym_4369 : AuxStruct224 ↪ T) (em : aux_sym_7954 x ↪ Fin w) (c : J → Bool ⊕ AuxStruct224 → F)

def aux_sym_7938 (t : Bool × L → F) : aux_sym_7418 := aux_sym_294 (∀ k, t (false, k) = t (true, k))
def aux_sym_3549 (b : J → F) (p : J × (Bool ⊕ AuxStruct224)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def aux_decl_340 (u : J → aux_sym_604 x w → F) (o : Option (aux_sym_5734 x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend aux_sym_4369 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def aux_decl_26 (c : Bool ⊕ AuxStruct224 → F) (u : aux_sym_604 x w → F) (σ : AuxStruct242 x w → F) (y : aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) : aux_sym_7418 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * aux_sym_7938 t
  else aux_sym_294 (u = 0 ∧ σ = 0) * aux_sym_7938 t
def aux_sym_79 (m : J → aux_sym_7954 x → F) (σ : J → AuxStruct242 x w → F) (κ : aux_sym_2821 x) (y : aux_sym_5465 J T x w → F) : aux_sym_7418 :=
  aux_sym_9593 κ.2 (Sum.elim (Sum.elim (aux_sym_3549 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def aux_sym_8561 : J → J := (aux_decl_130 c).choose
def aux_sym_96 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def AuxNs2836 : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ aux_sym_6589 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * aux_sym_6589 a
def AuxNs5469 : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def auxDef_4127 (act : F) (m : aux_sym_7954 x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  aux_sym_6589 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * aux_sym_6589 fun r => m (.inl r)

lemma aux_lem_202 {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma aux_lem_11034 (h : aux_sym_1152 c) : AuxNs262 c (aux_sym_8561 c) := (aux_decl_130 c).choose_spec h

variable {A c} {π : J → J}
lemma aux_iff_lem_1931 (h : AuxNs262 c π) (j) : π (π j) = j ∧ (π j = j → aux_sym_96 c j) ∧ (π j ≠ j → (aux_sym_96 c (π j) ↔ ¬ aux_sym_96 c j)) := by
  have := h j; have := h (π j); have := @aux_lem_202 _ (c j (.inl false)); have := @aux_lem_202 _ (c (π j) (.inl false))
  grind [aux_sym_96]
lemma aux_ne_lem_133 (h : AuxNs262 c π) {j} (n : π j ≠ j) (a : aux_sym_96 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [aux_sym_96]
lemma aux_ne_lem_105 (h : AuxNs262 c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma aux_eq_lem_2164 (h : AuxNs262 c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma aux_iff_lem_977 (h : AuxNs262 c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    aux_sym_1152 (fun j k => aux_sym_3549 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, auxDef_73 (fun j k => aux_sym_3549 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.aux_sym_60 _ (fun i m => ⟨not_not.1 fun o => aux_lem_202.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma aux_iff_lem_1375 (h : AuxNs262 c π) (y : J → L → F) :
    (∀ i j, auxDef_73 c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.aux_sym_60 c (fun _ a => ⟨a, aux_eq_lem_2164 h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma aux_decl_429 (h1 : AuxNs2836 A) {c : Bool ⊕ AuxStruct224 → F} {u σ y t} (h : aux_decl_26 A c u σ y t ≠ 0) :
    auxDef_4127 (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold aux_decl_26 at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := aux_lem_23864 (left_ne_zero_of_mul h)
    simp [auxDef_4127, wt, aux_sym_6589, funext_iff]

lemma prod_eq_lem_99 {u : J → aux_sym_604 x w → F} (z : ∀ j, auxDef_4127 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, aux_sym_7730 (aux_decl_340 aux_sym_4369 em c u o) = aux_sym_294 (aux_sym_1152 c ∧ ∀ j, u j = u (aux_sym_8561 c j)) := by
  simp only [aux_sym_7730, prod_eq_lem_128, Option.forall]
  refine aux_eq_lem_4920 (and_assoc.trans (and_congr (by simp only [aux_sym_1152, auxDef_73, aux_decl_340, Sum.elim_inl, Sum.elim_inr, aux_lem_10008]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := aux_lem_11034 c v
  generalize aux_sym_8561 c = π at h
  have k := fun o a => h.aux_sym_60 (V := Fin w) (fun j k => aux_decl_340 aux_sym_4369 em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => aux_lem_10008 aux_sym_4369 (fun k => c i (.inr k)) fun k => c j (.inr k)
  have aux_sym_5270 : (∀ i j, auxDef_73 (fun j k => aux_decl_340 aux_sym_4369 em c u none (j, .inl k)) i j →
      ∀ k, aux_decl_340 aux_sym_4369 em c u none (i, .inr k) = aux_decl_340 aux_sym_4369 em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, aux_eq_lem_2164 h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(aux_lem_10008 em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (aux_lem_10008 em _ _).2 e
  rw [aux_sym_5270]
  have aux_sym_5336 := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => aux_lem_202.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((aux_sym_5336 e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (aux_lem_202.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (aux_lem_202.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(aux_sym_5336 e r).1, ((aux_sym_5336 e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma aux_iff_lem_487 (h : AuxNs262 c π) {m : J → aux_sym_7954 x → F} (z : ∀ j, auxDef_4127 (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : aux_sym_2821 x) : aux_sym_1152 (fun j k => aux_sym_3549 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, auxDef_73 (fun j k => aux_sym_3549 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  aux_iff_lem_977 h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma aux_iff_lem_1969 (h : AuxNs262 c π) {m : J → aux_sym_7954 x → F} {σ : J → AuxStruct242 x w → F} (z : ∀ j, auxDef_4127 (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : aux_sym_2821 x, ∀ i j, auxDef_73 (fun j k => aux_sym_3549 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : aux_sym_2821 x => (aux_iff_lem_487 (L := aux_sym_5109 κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (aux_lem_202.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (aux_lem_202.1 a))).symm

end
end aux_sym_4249.AuxNs385.AuxNs5553
