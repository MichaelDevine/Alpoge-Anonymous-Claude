module

public import Proofs.Finset.FinsetCardSum72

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
def aux_sym_3549 (b : J → F) (p : J × (Bool ⊕ AuxStruct224)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def aux_decl_340 (u : J → aux_sym_604 x w → F) (o : Option (aux_sym_5734 x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend aux_sym_4369 (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def aux_decl_26 (c : Bool ⊕ AuxStruct224 → F) (u : aux_sym_604 x w → F) (σ : AuxStruct242 x w → F)
    (y : aux_sym_5109 x w → F) (t : Bool × aux_sym_5109 x w → F) : aux_sym_7418 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * aux_sym_7938 t
  else aux_sym_294 (u = 0 ∧ σ = 0) * aux_sym_7938 t
def aux_sym_79 (m : J → aux_sym_7954 x → F) (σ : J → AuxStruct242 x w → F) (κ : aux_sym_2821 x) (y : aux_sym_5465 J T x w → F) : aux_sym_7418 :=
  aux_sym_9593 κ.2 (Sum.elim (Sum.elim (aux_sym_3549 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def aux_sym_8561 : J → J := (aux_decl_130 c).choose
def aux_sym_96 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def AuxNs2836 : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ aux_sym_6589 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * aux_sym_6589 a
def AuxNs5469 : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def auxDef_4127 (act : F) (m : aux_sym_7954 x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  aux_sym_6589 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * aux_sym_6589 fun r => m (.inl r)

lemma aux_lem_202 {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma aux_lem_11034 (h : aux_sym_1152 c) : AuxNs262 c (aux_sym_8561 c) := by
  exact (aux_decl_130 c).choose_spec h

variable {A c} {π : J → J}
lemma aux_iff_lem_1931 (h : AuxNs262 c π) (j) :
    π (π j) = j ∧ (π j = j → aux_sym_96 c j) ∧ (π j ≠ j → (aux_sym_96 c (π j) ↔ ¬ aux_sym_96 c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [aux_sym_96, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma aux_ne_lem_133 (h : AuxNs262 c π) {j} (n : π j ≠ j) (a : aux_sym_96 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma aux_ne_lem_105 (h : AuxNs262 c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma aux_eq_lem_2164 (h : AuxNs262 c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma aux_iff_lem_977 (h : AuxNs262 c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    aux_sym_1152 (fun j k => aux_sym_3549 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, auxDef_73 (fun j k => aux_sym_3549 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.aux_sym_60 _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma aux_iff_lem_1375 (h : AuxNs262 c π) (y : J → L → F) :
    (∀ i j, auxDef_73 c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.aux_sym_60 c (fun _ e => ⟨e, aux_eq_lem_2164 h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma aux_decl_429 (h1 : AuxNs2836 A) {c : Bool ⊕ AuxStruct224 → F} {u σ y t} (h : aux_decl_26 A c u σ y t ≠ 0) :
    auxDef_4127 (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold aux_decl_26 at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := AuxNs385.aux_lem_23864 (left_ne_zero_of_mul h)
    simp [auxDef_4127, aux_sym_6589, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma prod_eq_lem_99 {u : J → aux_sym_604 x w → F} (z : ∀ j, auxDef_4127 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, aux_sym_7730 (aux_decl_340 aux_sym_4369 em c u o) = aux_sym_294 (aux_sym_1152 c ∧ ∀ j, u j = u (aux_sym_8561 c j)) := by
  have S := fun π (hI : AuxNs262 c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.aux_sym_60 (V := Fin w) (fun j k => aux_decl_340 aux_sym_4369 em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, aux_eq_lem_2164 hI a⟩, ⟨by_contra fun n => aux_lem_202.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => aux_lem_10008 aux_sym_4369 (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [aux_sym_7730, prod_eq_lem_128]
  refine aux_eq_lem_4920 ⟨fun H => ?_, fun ⟨aux_sym_6589, hu⟩ o => ?_⟩
  · have aux_sym_6589 : aux_sym_1152 c := by simpa [aux_sym_1152, auxDef_73, aux_decl_340, aux_lem_10008] using (H none).1
    have hI := aux_lem_11034 c            aux_sym_6589
    have hm : ∀ j k, u j (.inl k) = u (aux_sym_8561 c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (aux_lem_10008 em (u j ∘ Sum.inl) (u (aux_sym_8561 c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨aux_sym_6589, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (aux_lem_202.1 b), (z _).2 r i (aux_lem_202.1 (by rwa [hm] at b))]
  · have T := S _ (aux_lem_11034 c aux_sym_6589) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [aux_decl_340, hu i]⟩

lemma aux_iff_lem_487 (h : AuxNs262 c π) {m : J → aux_sym_7954 x → F} (z : ∀ j, auxDef_4127 (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : aux_sym_2821 x) : aux_sym_1152 (fun j k => aux_sym_3549 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, auxDef_73 (fun j k => aux_sym_3549 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact aux_iff_lem_977 h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma aux_iff_lem_1969 (h : AuxNs262 c π) {m : J → aux_sym_7954 x → F} {σ : J → AuxStruct242 x w → F}
    (z : ∀ j, auxDef_4127 (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : aux_sym_2821 x, ∀ i j, auxDef_73 (fun j k => aux_sym_3549 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((aux_iff_lem_487 h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((aux_iff_lem_487 h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (aux_lem_202.1 a), z' _ b c k (aux_lem_202.1 (by rwa [e j] at a))]

end
end aux_sym_4249.AuxNs385.AuxNs5553
