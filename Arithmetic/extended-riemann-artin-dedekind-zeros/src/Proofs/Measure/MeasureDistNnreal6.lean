module

public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureDistNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]

theorem aux_lem_2926 {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : AuxNs234 f) : AuxNs234 (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, hp⟩ := p
        have hy : y' = y := congrArg Prod.snd hp
        subst hy
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem aux_lem_13668 {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Γ' → Γ} (hf : AuxNs234 f) (hbij : ∀ d, Function.Bijective fun a => act' a d)
    (hcomm : ∀ a d, f (act' a d) = act (f a) d) : Le act' (aux_sym_254 f hf ξ) y δ := by
  refine ⟨hbij, fun A X h_step_34477 => ?_⟩
  have hU : AuxNs2909 fun o => (f (A o), X o) := AuxNs2909.comp h_step_34477 (aux_lem_2926 (Y := Δ) hf)
  have h3 := h.2 (fun o => f (A o)) X hU
  show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y X) (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y X) ≤ δ
  simp only [hcomm]
  exact h3

theorem of_nnreal_lem_32 {Θ : Type} [Fintype Θ] {act : Γ → Δ → Γ}
    (hbij : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (hφ : ∀ a d, φ (act a d) = φ a) :
    Le act (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ)) (aux_sym_256 : AuxStruct302 w Δ) 0 := by
  refine ⟨hbij, fun A X _ => ?_⟩
  have hY : (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ)).Y (fun o => act (A o) (X o)) = (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ)).Y A := by
    show (aux_sym_256 : AuxStruct302 w Γ).Y (fun o => act (A o) (X o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (act (A o) (X o))) =
      (aux_sym_256 : AuxStruct302 w Γ).Y A ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (A o))
    simp only [hφ]
    rfl
  rw [hY, dist_self]

end aux_sym_10207.AuxNs207.MeasureDistNs
