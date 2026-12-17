module
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureDistNs23

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem aux_lem_15097 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : aux_sym_1797 → Γ'} (h : AuxNs2909 E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : AuxNs2909 (f ∘ E) :=
  h.comp (aux_sym_4249.aux_sym_1256.aux_lem_18682 (Equiv.ofBijective f hf))

theorem aux_exists_lem_157 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 A X)) : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 (aux_sym_352 A U) X) := by
  obtain ⟨U, hU, hi⟩ := aux_lem_9289 Φ h.1
  have h3 : AuxNs2909 (aux_sym_352 U (aux_sym_352 A X)) := aux_sym_3104.2 ⟨hU, h, hi⟩
  exact ⟨U, aux_lem_15097 h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem aux_exists_lem_502 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 A X)) : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 A (aux_sym_352 X U)) := by
  obtain ⟨U, hU, hi⟩ := aux_lem_9289 Φ h.1
  have h3 : AuxNs2909 (aux_sym_352 U (aux_sym_352 A X)) := aux_sym_3104.2 ⟨hU, h, hi⟩
  exact ⟨U, aux_lem_15097 h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem aux_lem_5285 {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : aux_sym_1797 → Γ'} {X : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 A X)) :
    AuxNs2909 (aux_sym_352 (fun o => act (A o) (X o)) X) := by
  refine aux_lem_15097 h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem dist_le_lem_79 {Γ' : Type} (Z : aux_sym_1797 → Γ') (u u' : w.A.M.F) : dist (aux_decl_921 Z u) (aux_decl_921 Z u') ≤ dist u u' := by
  simpa [aux_decl_921] using (AuxNs355.aux_lem_19695 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem aux_eq_lem_13515 {h_step_36240 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d)
    (A : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ) (u : w.A.M.F) :
    aux_decl_921 (aux_sym_352 X fun o => h_step_36240 (A o) (X o)) u = aux_decl_921 (aux_sym_352 X A) u := by
  refine aux_eq_lem_9214 (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem aux_lem_14883 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {h_step_36240 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d) (hfst : ∀ p d, (act p d).1 = h_step_36240 p.1 d)
    {ξ : AuxStruct302 w (Γ × Φ)} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le h_step_36240 (push ξ) y δ := by
  refine ⟨h₀, fun A X h_step_34477 => ?_⟩
  obtain ⟨U, hU⟩ := aux_exists_lem_157 Φ h_step_34477
  obtain ⟨hAU, hX, hi⟩ := aux_sym_3104.1 hU
  have h_step_16059 : (fun o => act (aux_sym_352 A U o) (X o)) =
      aux_sym_352 (fun o => h_step_36240 (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := aux_lem_5285 h.1 hU
  rw [h_step_16059] at hU'
  obtain ⟨h_step_34376, -, hi'⟩ := aux_sym_3104.1 hU'
  have hd := h.2 (aux_sym_352 A U) X hU
  rw [h_step_16059] at hd
  have aux_sym_10766 : AuxNs3846 (y.Y X) := aux_lem_25551 w.A.prod (y.mean X hX)
  have p1 := aux_eq_lem_11515 hi.symm (fun _ _ e => congrArg Prod.fst e) aux_sym_10766 (y.fix X hX) (ξ.fix _ hAU)
  have p2 := aux_eq_lem_11515 hi'.symm (fun _ _ e => congrArg Prod.fst e) aux_sym_10766 (y.fix X hX) (ξ.fix _ h_step_34376)
  rw [aux_eq_lem_13515 h₀] at p2
  rw [aux_eq_lem_14559 ξ A U hAU, aux_eq_lem_14559 ξ _ _ h_step_34376, aux_sym_7494 _ (y.Y X), aux_sym_7494 _ (y.Y X), ← p1, ← p2]
  refine (dist_le_lem_79 _ _ _).trans ?_
  rw [aux_sym_7494 (y.Y X), aux_sym_7494 (y.Y X)]
  exact hd

theorem aux_lem_29895 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {h_step_36240 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = h_step_36240 a p.1) {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le h_step_36240 ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X h_step_34477 => ?_⟩
  obtain ⟨U, hU⟩ := aux_exists_lem_502 Φ h_step_34477
  obtain ⟨hA, h_step_36681, hi⟩ := aux_sym_3104.1 hU
  have hact : (fun o => act (A o) (aux_sym_352 X U o)) = fun o => h_step_36240 (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := aux_lem_5285 h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := aux_sym_3104.1 hU'
  have hd := h.2 A (aux_sym_352 X U) hU
  rw [hact] at hd
  have p1 := aux_eq_lem_11515 hi (fun _ _ e => congrArg Prod.fst e) (aux_lem_25551 w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ h_step_36681)
  have p2 := aux_eq_lem_11515 hi' (fun _ _ e => congrArg Prod.fst e) (aux_lem_25551 w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ h_step_36681)
  have e : ∀ u : w.A.M.F, aux_decl_921 (aux_sym_352 (fun o => h_step_36240 (A o) (X o)) X) u = aux_decl_921 (aux_sym_352 A X) u := by
    intro u
    rw [aux_eq_lem_9214 (Z' := aux_sym_352 X fun o => h_step_36240 (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), aux_eq_lem_13515 h₀,
      aux_eq_lem_9214 (Z := aux_sym_352 X A) (Z' := aux_sym_352 A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [aux_eq_lem_14559 y X U h_step_36681, ← p1, ← p2]
  exact (dist_le_lem_79 _ _ _).trans hd

theorem aux_lem_15562 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {h_step_36240 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d)
    (hfst : ∀ p r, (act p r).1 = h_step_36240 p.1 r.1) {ξ : AuxStruct302 w (Γ × Φ)} {y : AuxStruct302 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le h_step_36240 (push ξ) (push y) δ :=
  aux_lem_29895 (act := fun a r => h_step_36240 a r.1) (fun _ _ => rfl)
    (aux_lem_14883 (h_step_36240 := fun a r => h_step_36240 a r.1) (fun r => h₀ r.1) hfst h)

end aux_sym_10207.AuxNs207.MeasureDistNs23
