module

public import Proofs.ZMod.ZmodFinsetCard22

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5211
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n aux_sym_1352 : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a + 1)) (cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F)

lemma aux_eq_lem_9610 {cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → aux_sym_7815 l) : auxDef_274 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma option_eq_lem_19 (Λ : Type) (f : (Λ → aux_sym_7815 l) → aux_sym_7418) :
    ∃ (h_step_13632 : Fin aux_sym_1352 → F) (sh : Fin (a + 1) × Fin l → F) (aux_sym_5420 : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.aux_sym_6738 Λ f → ∀ w, f w = auxDef_274 e cd h_step_13632 sh fun r => (aux_sym_5420 r).elim 0 w := by
  by_cases hf : 𝓜.aux_sym_6738 Λ f
  · obtain ⟨k, arg, s, hs⟩ := hf
    exact ⟨cd k, fun q => Function.extend (e k) s 0 q.1 q.2, Function.extend (e k) arg default,
      fun hc _ w => by simp [hs, auxDef_274, hc.eq_iff, (e k).injective.extend_apply]⟩
  · exact ⟨0, 0, default, fun _ h => absurd h hf⟩

def auxDef_12063 {Λ : Type} (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Fin aux_sym_1352 → F := (option_eq_lem_19 e cd Λ f).choose
def auxDef_4120 {Λ : Type} (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Fin (a + 1) × Fin l → F := (option_eq_lem_19 e cd Λ
    f).choose_spec.choose
def optionDef_20 {Λ : Type} (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Fin (a + 1) → Option Λ :=
  (option_eq_lem_19 e cd Λ f).choose_spec.choose_spec.choose
lemma aux_eq_lem_15746 {Λ : Type} {f : (Λ → aux_sym_7815 l) → aux_sym_7418} (hc : cd.Injective) (h : 𝓜.aux_sym_6738 Λ f) (w : Λ → aux_sym_7815
    l) :
    f w = auxDef_274 e cd (auxDef_12063 e cd f) (auxDef_4120 e cd f) fun r => (optionDef_20 e cd f r).elim 0 w :=
  (option_eq_lem_19 e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → aux_sym_7815 l) → aux_sym_7418)

def aux_sym_6774 : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def aux_sym_47 (b : Bool) (j : C ⊕ Λ) : Prop := cond b (aux_sym_6774 st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def aux_sym_9429 (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (optionDef_20 e cd (op c) r).map st = some none then none else optionDef_20 e cd (op c) r) some
def aux_sym_7405 (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : aux_sym_5898 aux_sym_1352 l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => auxDef_12063 e cd (op c)) 0) (Sum.elim (j.elim (fun c => auxDef_4120 e cd (op c)) 0)
    fun p => cn (aux_sym_9429 e cd st op j p.1) p.2)

lemma aux_ne_lem_45 {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : aux_sym_47 st op b j) (r : Fin (a
    + 1)) :
    aux_sym_9429 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [aux_sym_9429, Sum.elim_inl]; split_ifs with h <;> aesop
  · rintro ⟨⟩; cases b <;> simp [aux_sym_47, aux_sym_6774, hi] at hj

lemma eq_of_option_lem_26 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.aux_sym_6738 Λ (op c)) {w : Λ
    → aux_sym_7815 l}
    (hw : ∀ i, st i = none → w i = 0) :
    auxDef_274 e cd (fun k => aux_sym_7405 e cd st op cn (.inl c) (.inl k)) (fun k => aux_sym_7405 e cd st op cn (.inl c)
      (.inr (.inl k)))
      (fun r => (aux_sym_9429 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [aux_eq_lem_15746 e cd hc h w]; congr 1; funext r; simp only [aux_sym_9429, Sum.elim_inl]; split_ifs <;> aesop

variable {aux_sym_9075 aux_sym_8519 : Type} [Fintype aux_sym_9075] [Fintype aux_sym_8519] (aux_sym_2891 : aux_sym_9075 → Option (C ⊕ Λ)) (aux_sym_4919 : aux_sym_8519 → Option (C ⊕
    Λ))

def aux_sym_6593 : aux_sym_9075 × Fin (a + 1) ⊕ aux_sym_8519 → Option Λ :=
  Sum.elim (fun j => (aux_sym_2891 j.1).bind (aux_sym_9429 e cd st op · j.2)) fun s => (aux_sym_4919 s).bind (aux_sym_9429 e cd st op · 0)

lemma aux_iff_lem_1598 (hi : ∀ j, aux_sym_47 st op false j ↔ ∃ s, aux_sym_2891 s = some j) (ho : ∀ j, aux_sym_47 st op true j ↔ ∃ s,
    aux_sym_4919 s = some j)
    (i : Λ) : (∀ j, aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [aux_sym_6593, hs', aux_sym_9429])
  · rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    exacts [aux_ne_lem_45 e cd st op hs ((hi j).2 ⟨s, h1⟩) r h2, aux_ne_lem_45 e cd st op hs ((ho j).2
      ⟨s, h1⟩) 0 h2]

lemma prod_eq_of_option_lem_2 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k,
    cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.aux_sym_6738 Λ (op c)) (hi : ∀ j, aux_sym_47 st op false j ↔ ∃ s, aux_sym_2891 s = some j)
    (hu : ∀ s s' j, aux_sym_2891 s = some j → aux_sym_2891 s' = some j → s = s') {w : Λ → aux_sym_7815 l} (hw : ∀ i, st i = none →
      w i = 0) :
    ∏ s, auxDef_274 e cd (fun k => (aux_sym_2891 s).elim 0 (aux_sym_7405 e cd st op cn) (.inl k))
      (fun k => (aux_sym_2891 s).elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inl k)))
      (fun r => (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  trans ∏ s, (aux_sym_2891 s).elim 1 (Sum.elim (op · w) 1)
  · refine prod_congr rfl fun s _ => ?_
    rcases hs : aux_sym_2891 s with _ | c | i <;> try exact aux_eq_lem_9610 e h0 _ _
    simp only [aux_sym_6593, Sum.elim_inl, hs]
    exact eq_of_option_lem_26 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
  rw [← prod_filter_ne_one]
  refine (prod_image (f := fun o : Option (C ⊕ Λ) => o.elim 1 (Sum.elim (op · w) 1))
    fun s hs s' _ h' => ?_).symm.trans ((prod_subset (subset_univ _) fun o _ ho => ?_).trans
    (by simp))
  · rcases hj : aux_sym_2891 s with _ | j; · simp [hj] at hs
    exact hu s s' j hj (h' ▸ hj)
  · rcases o with _ | c | i <;> try rfl
    by_contra aux_sym_8036
    obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun h1 => aux_sym_8036 (by simp [h1])
    exact ho (mem_image.2 ⟨s, by simpa [hs] using aux_sym_8036, hs⟩)

lemma aux_iff_lem_430 (ho : ∀ j, aux_sym_47 st op true j ↔ ∃ s, aux_sym_4919 s = some j) (x : T → aux_sym_7815 l) (w : Λ → aux_sym_7815 l) :
    (∀ i, aux_sym_305 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((aux_sym_4919 s).bind (aux_sym_6774 st)).elim 0 x = (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 (.inr s)).elim 0 w := by
  constructor
  · refine fun H => ⟨fun i hi => by simpa [hi, aux_sym_305] using H i, fun s => ?_⟩
    rcases hs : aux_sym_4919 s with _ | _ | i
    · simp [aux_sym_6593, hs]
    · simpa [aux_sym_47, aux_sym_6774] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩; have h2 := H i
      rcases hst : st i with _ | _ | t <;> simp_all [aux_sym_47, aux_sym_6774, aux_sym_6593, aux_sym_9429, aux_sym_305]
  · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
    iterate 2 simp_all [aux_sym_305]
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [aux_sym_47, aux_sym_6774, hst])
      simpa [aux_sym_6593, hs, aux_sym_6774, aux_sym_9429, hst, aux_sym_305, eq_comm] using h2 s

lemma sum_prod_of_option_lem_2 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (aux_sym_7077 : cn none = 0) (hc :
    cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.aux_sym_6738 Λ (op c))
    (hi : ∀ j, aux_sym_47 st op false j ↔ ∃ s, aux_sym_2891 s = some j) (ho : ∀ j, aux_sym_47 st op true j ↔ ∃ s, aux_sym_4919 s =
      some j)
    (hu : ∀ s s' j, aux_sym_2891 s = some j → aux_sym_2891 s' = some j → s = s') (x : T → aux_sym_7815 l) :
    aux_sym_9184 e cd (fun s => (aux_sym_2891 s).elim 0 (aux_sym_7405 e cd st op cn))
      (fun s k => (aux_sym_4919 s).elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((aux_sym_4919 s).bind
        (aux_sym_6774 st)).elim 0 x) =
      ∑ w, aux_sym_294 (∀ i, aux_sym_305 x (st i) (w i)) * ∏ c, op c w := by
  have hS := aux_iff_lem_430 e cd st op aux_sym_2891 aux_sym_4919 ho x
  simp only [aux_sym_9184, aux_sym_294, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (congrArg (Finset.sum · _) (?_ : _ = image (fun w J => (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 (.inl J)).elim
    0 w)
    (filter (fun w => ∀ i, aux_sym_305 x (st i) (w i)) univ))).trans ((sum_image fun w hw w' hw' h =>
    funext fun i => ?_).trans (sum_congr rfl fun w hw =>
    prod_eq_of_option_lem_2 e cd st op aux_sym_2891 aux_sym_4919 hc h0 h hi hu ((hS w).1 (mem_filter.1 hw).2).1))
  · ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (Iff.of_eq (congrArg (aux_sym_3535 · _) (funext₂ fun J k => ?_))).trans
      ((iff_of_option_lem_5 aux_sym_7077 (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919) _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [aux_sym_6593, Sum.elim_inl, Sum.elim_inr] <;>
        [cases aux_sym_2891 s; cases aux_sym_4919 s] <;> simp [aux_sym_7405, aux_sym_7077]
    simp only [aux_iff_lem_1598 e cd st op aux_sym_2891 aux_sym_4919 hi ho]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hS, funext_iff, eq_comm, and_assoc, and_comm,
      and_left_comm]
  by_cases hs : st i = none
  · rw [((hS w).1 (by simpa using hw)).1 i hs, ((hS w').1 (by simpa using hw')).1 i hs]
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    simpa [aux_sym_6593, hs', aux_sym_9429] using congrFun h (s, 0)

end
end aux_sym_4249.AuxNs385.AuxNs5211
