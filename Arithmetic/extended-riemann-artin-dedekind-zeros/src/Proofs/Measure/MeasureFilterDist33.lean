module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs6057

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_26843 {Γ₀ h_step_54303 : Type} [Fintype Γ₀] [Fintype h_step_54303] {f : Γ₀ → h_step_54303 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : AuxNs234 (fun p : Γ₀ × h_step_54303 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × h_step_54303 // f p.1 p.2 = c} ≃ h_step_54303 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem aux_lem_1568 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : AuxNs462 ξ S Λ e) (h_step_31128 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : AuxNs234 g₁) (g₂ : Δ' → Δ) (hg₂ : AuxNs234 g₂)
    (h_step_36100 : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : aux_sym_1797 → Γ') (R : aux_sym_1797 → Δ'), AuxNs2909 (fun o => (P o, R o)) →
      AuxNs2909 (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : aux_sym_1797 → Γ') (R : aux_sym_1797 → Δ'), AuxNs2909 (fun o => (P o, R o)) →
      aux_sym_297 (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (aux_sym_254 g₁ hg₁ ξ) (aux_sym_254 g₂ hg₂ y) (δ + e + Λ * aux_sym_406 τ S) := by
  refine ⟨h_step_36100, fun P R hPR => ?_⟩
  have h_step_34477 := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) h_step_34477
  have hX1 : AuxNs2909 fun o => act (g₁ (P o)) (g₂ (R o)) :=
    aux_lem_24513 (aux_lem_26843 h.1) (fun o => (g₁ (P o), g₂ (R o))) h_step_34477
  have hX2 : AuxNs2909 fun o => g₁ (act' (P o) (R o)) :=
    aux_lem_24513 hg₁ _ (aux_lem_24513 (aux_lem_26843 h_step_36100) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ h_step_31128 hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * aux_sym_406 τ S
  have h3 := aux_sym_10020.dist_lem_19 (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end aux_sym_10207.aux_sym_86.AuxNs6057
