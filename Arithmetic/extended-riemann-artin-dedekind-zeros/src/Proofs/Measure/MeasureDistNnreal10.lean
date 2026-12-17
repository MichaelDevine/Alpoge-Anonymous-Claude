module
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureDistNs22

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem aux_lem_23373 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : aux_sym_1797 → Γ}
    {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) : AuxNs2909 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact AuxNs2909.comp h (aux_lem_18682 (Equiv.ofBijective _ hg))

private theorem aux_eq_lem_5859 {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) (ξ aux_sym_444 : AuxStruct302 w Γ)
    (y y' : AuxStruct302 w Δ) :
    (ξ.Y A ⊞₂ aux_sym_444.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (aux_sym_444.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := aux_sym_3104.1 h
  have hm : (ξ.Y A ⊞₂ aux_sym_444.Y A).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean A hA, aux_sym_444.mean A hA, add_zero]
  exact ((dist_eq_lem_155 (W := w.A.toAuxStruct53) hi (aux_lem_17726 (ξ.mean A hA)) (aux_lem_17726 (aux_sym_444.mean A hA))
    (aux_lem_17726 hm) (ξ.fix A hA) (aux_sym_444.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem aux_eq_lem_10604 {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) (ξ : AuxStruct302 w Γ)
    (y p : AuxStruct302 w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := aux_sym_3104.1 h
  exact (dist_eq_lem_62 (W := w.A.toAuxStruct53) hi (aux_lem_17726 (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem aux_lem_398 {act : Γ → Δ → Γ} {ξ aux_sym_444 : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act aux_sym_444 y' δ') : Le act (add ξ aux_sym_444) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have h_step_37853 := aux_lem_23373 h.1 h_step_34477
  show dist ((ξ.Y A ⊞₂ aux_sym_444.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ aux_sym_444.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [aux_eq_lem_5859 h_step_34477, aux_eq_lem_5859 h_step_37853]
  exact (dist_lem_19 _ _ _ _).trans (add_le_add (h.2 A X h_step_34477) (h'.2 A X h_step_34477))

theorem aux_lem_278 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : AuxStruct302 w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have h_step_37853 := aux_lem_23373 h.1 h_step_34477
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [aux_eq_lem_10604 h_step_34477, aux_eq_lem_10604 h_step_37853]
  have h1 := dist_lem_19 (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X h_step_34477)

end aux_sym_10207.AuxNs207.MeasureDistNs22
