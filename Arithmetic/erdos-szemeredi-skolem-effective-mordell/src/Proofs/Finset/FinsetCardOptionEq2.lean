module

public import Proofs.ZMod.ZmodFinsetCard3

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
  by_cases h : 𝓜.aux_sym_6738 Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [auxDef_274, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def auxDef_12063 {Λ : Type} (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Fin aux_sym_1352 → F := (option_eq_lem_19 e cd Λ f).choose
def auxDef_4120 {Λ : Type} (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Fin (a + 1) × Fin l → F := (option_eq_lem_19 e cd Λ f).choose_spec.choose
def optionDef_20 {Λ : Type} (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Fin (a + 1) → Option Λ :=
  (option_eq_lem_19 e cd Λ f).choose_spec.choose_spec.choose
lemma aux_eq_lem_15746 {Λ : Type} {f : (Λ → aux_sym_7815 l) → aux_sym_7418} (hc : cd.Injective) (h : 𝓜.aux_sym_6738 Λ f) (w : Λ → aux_sym_7815 l) :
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

lemma aux_ne_lem_45 {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : aux_sym_47 st op b j) (r : Fin (a + 1)) :
    aux_sym_9429 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [aux_sym_9429, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [aux_sym_47, aux_sym_6774, hi] at hj

lemma eq_of_option_lem_26 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.aux_sym_6738 Λ (op c)) {w : Λ → aux_sym_7815 l}
    (hw : ∀ i, st i = none → w i = 0) :
    auxDef_274 e cd (fun k => aux_sym_7405 e cd st op cn (.inl c) (.inl k)) (fun k => aux_sym_7405 e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (aux_sym_9429 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [aux_eq_lem_15746 e cd hc h]
  refine congrArg (auxDef_274 e cd _ _) (funext fun r => ?_)
  simp only [aux_sym_9429, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {aux_sym_9075 aux_sym_8519 : Type} [Fintype aux_sym_9075] [Fintype aux_sym_8519] (aux_sym_2891 : aux_sym_9075 → Option (C ⊕ Λ)) (aux_sym_4919 : aux_sym_8519 → Option (C ⊕ Λ))

def aux_sym_6593 : aux_sym_9075 × Fin (a + 1) ⊕ aux_sym_8519 → Option Λ :=
  Sum.elim (fun j => (aux_sym_2891 j.1).bind (aux_sym_9429 e cd st op · j.2)) fun s => (aux_sym_4919 s).bind (aux_sym_9429 e cd st op · 0)

lemma aux_iff_lem_1598 (hi : ∀ j, aux_sym_47 st op false j ↔ ∃ s, aux_sym_2891 s = some j) (ho : ∀ j, aux_sym_47 st op true j ↔ ∃ s, aux_sym_4919 s = some j)
    (i : Λ) : (∀ j, aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [aux_sym_6593, hs, aux_sym_9429])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact aux_ne_lem_45 e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact aux_ne_lem_45 e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma prod_eq_of_option_lem_2 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.aux_sym_6738 Λ (op c)) (hi : ∀ j, aux_sym_47 st op false j ↔ ∃ s, aux_sym_2891 s = some j)
    (hu : ∀ s s' j, aux_sym_2891 s = some j → aux_sym_2891 s' = some j → s = s') {w : Λ → aux_sym_7815 l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, auxDef_274 e cd (fun k => (aux_sym_2891 s).elim 0 (aux_sym_7405 e cd st op cn) (.inl k))
      (fun k => (aux_sym_2891 s).elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inl k)))
      (fun r => (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_eq_of_option_lem_7 aux_sym_2891 (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [aux_sym_6593, Sum.elim_inl]
    rcases hs : aux_sym_2891 s with _ | c | i
    · exact aux_eq_lem_9610 e h0 _ _
    · exact eq_of_option_lem_26 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact aux_eq_lem_9610 e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma aux_iff_lem_430 (ho : ∀ j, aux_sym_47 st op true j ↔ ∃ s, aux_sym_4919 s = some j) (x : T → aux_sym_7815 l) (w : Λ → aux_sym_7815 l) :
    (∀ i, aux_sym_305 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((aux_sym_4919 s).bind (aux_sym_6774 st)).elim 0 x = (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, aux_sym_305] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : aux_sym_4919 s with _ | c | i
    · simp [aux_sym_6593, hs]
    · simpa [aux_sym_47, aux_sym_6774] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [aux_sym_47, aux_sym_6774, aux_sym_305, aux_sym_6593, aux_sym_9429]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [aux_sym_47, aux_sym_6774, d])
      simpa [aux_sym_6593, hs, aux_sym_6774, d, aux_sym_9429, aux_sym_305, eq_comm] using H.2 s

lemma sum_prod_of_option_lem_2 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (aux_sym_7077 : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.aux_sym_6738 Λ (op c))
    (hi : ∀ j, aux_sym_47 st op false j ↔ ∃ s, aux_sym_2891 s = some j) (ho : ∀ j, aux_sym_47 st op true j ↔ ∃ s, aux_sym_4919 s = some j)
    (hu : ∀ s s' j, aux_sym_2891 s = some j → aux_sym_2891 s' = some j → s = s') (x : T → aux_sym_7815 l) :
    aux_sym_9184 e cd (fun s => (aux_sym_2891 s).elim 0 (aux_sym_7405 e cd st op cn))
      (fun s k => (aux_sym_4919 s).elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((aux_sym_4919 s).bind (aux_sym_6774 st)).elim 0 x) =
      ∑ w, aux_sym_294 (∀ i, aux_sym_305 x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (aux_sym_9429 e cd st op · r)) := by
    rintro (_ | _) _
    · exact aux_sym_7077.symm
    · rfl
  have e2 : Sum.elim (fun (j : aux_sym_9075 × _) k => (aux_sym_2891 j.1).elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (aux_sym_4919 s).elim 0 (aux_sym_7405 e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [aux_sym_9184, e2]
  simp only [iff_of_option_lem_5 aux_sym_7077, aux_iff_lem_1598 e cd st op aux_sym_2891 aux_sym_4919 hi ho]
  simp only [aux_iff_lem_430 e cd st op aux_sym_2891 aux_sym_4919 ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_eq_lem_328 (fun w j => (aux_sym_6593 e cd st op aux_sym_2891 aux_sym_4919 (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, prod_eq_of_option_lem_2 e cd st op aux_sym_2891 aux_sym_4919 hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [aux_sym_6593, hs, aux_sym_9429] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end aux_sym_4249.AuxNs385.AuxNs5211
