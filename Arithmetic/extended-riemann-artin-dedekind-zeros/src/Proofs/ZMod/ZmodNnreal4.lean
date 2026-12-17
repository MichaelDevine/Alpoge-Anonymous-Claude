module

public import Proofs.ZMod.ZmodNnrealFinset5
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs710

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs200.AuxNs319

private theorem aux_lem_26044 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : aux_sym_1797 → Γ}
    {X : aux_sym_1797 → Δ'} (f : Δ' → Δ) (h : AuxNs2909 (aux_sym_352 A X)) (hf : AuxNs2909 fun o => f (X o)) :
    AuxNs2909 (aux_sym_352 A fun o => f (X o)) := by
  rw [aux_sym_3104] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem aux_lem_13204 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ}
    (h : AuxNs2909 (aux_sym_352 A B)) : AuxNs2909 (aux_sym_352 B A) := by
  rw [aux_sym_3104] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem aux_lem_978 {w : AuxNs1686} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : aux_sym_1797 → Δ', AuxNs2909 X → AuxNs2909 fun o => f (X o)) (y' : AuxStruct302 w Δ')
    (hy : ∀ X : aux_sym_1797 → Δ', AuxNs2909 X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_step_34477 => ?_⟩
  have hX : AuxNs2909 X := (aux_sym_3104.mp h_step_34477).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (aux_lem_26044 f h_step_34477 (hf X hX))

private theorem aux_eq_lem_15858 {w : AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : AuxStruct302 w (Γ × Δ))
    (X : aux_sym_1797 → Δ) :
    (AuxStruct302.proj y).Y X = (push (AuxNs207.aux_sym_254 (Equiv.prodComm Δ Γ) (aux_sym_4249.aux_sym_1256.aux_lem_18682 _) y)).Y X := by
  by_cases hU : ∃ U : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 X U)
  · rw [AuxStruct302.aux_eq_lem_10801 y hU.choose X (aux_lem_13204 hU.choose_spec)]
    show _ = auxDef_1542 _ X
    unfold auxDef_1542
    rw [dite_eq_left hU]
    rfl
  · show AuxStruct302.aux_sym_7293 y X = auxDef_1542 _ X
    unfold AuxStruct302.aux_sym_7293 auxDef_1542
    have hC : ¬∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X) := fun ⟨C, hC⟩ => hU ⟨C, aux_lem_13204 hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem of_zmod_nnreal_lem_87 {w : AuxNs1686} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (aux_sym_9563 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (aux_sym_9563 α)] (y : AuxStruct302 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : AuxStruct302 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le zmodDef_147 ξ y δ) :
    Le zmodDef_147 ξ (zmodNnrealDef_36 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ aux_sym_565 σ₁ σ₀ := by
    intro k; simp [aux_sym_565]
  have key : ∀ (C : zmodDef_177 N (aux_sym_565 σ₁ σ₀) q aux_sym_9563) (K : zmodDef_49 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q'))
      (k : σ₁ × Fin N), zmodDef_61 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold zmodDef_61
    rw [dite_eq_right (hk k)]
  have h1 := aux_lem_978 h (zmodDef_61 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563)
    (aux_lem_22114 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563)
    (y.aux_sym_254 (zmodDef_61 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563) (aux_lem_22114 N _ q _ aux_sym_9563)) (fun _ _ => rfl)
  have h2 := aux_lem_278 h1 ((AuxStruct302.aux_sym_8746 (Γ := zmodDef_177 N (aux_sym_565 σ₁ σ₀) q aux_sym_9563) ρ).aux_sym_254 Prod.fst
    (aux_lem_20910 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563))
  have h3 := aux_lem_28672 h2 (aux_sym_4249.aux_sym_1256.aux_lem_18682
    (Equiv.prodComm (zmodDef_49 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q')) (zmodDef_177 N (aux_sym_565 σ₁ σ₀) q aux_sym_9563)))
  have h4 := aux_lem_29895
    (h_step_36240 := fun (a : ∀ k, ZMod (Q k)) (K : zmodDef_49 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [zmodDef_147, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := aux_lem_978 h4 (zmodDef_294 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q'))
    (of_zmod_lem_113 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q')) (zmodNnrealDef_36 N (aux_sym_565 σ₁ σ₀) q (auxDef_4718 q q') aux_sym_9563 y ρ)
    (fun X _ => aux_eq_lem_15858 _ _)
  convert h5 using 1
  funext a d k
  simp only [zmodDef_147, zmodDef_294]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [auxDef_9962, aux_sym_565] using hl

end aux_sym_10207.AuxNs200.AuxNs710
