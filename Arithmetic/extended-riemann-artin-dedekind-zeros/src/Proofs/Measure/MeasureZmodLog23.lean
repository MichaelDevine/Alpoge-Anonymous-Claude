module

public import Proofs.Measure.MeasureZmodCoprime9
public import Proofs.Measure.MeasureZmodDistLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs710

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem of_zmod_log_lem_14 {w : AuxNs1686} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' aux_sym_9563 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]
    (y : AuxStruct302 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : AuxNs462 y S Λ e)
    (hS : Real.log (Fintype.card (zmodDef_177 N ch q aux_sym_9563)) ≤ S) :
    AuxNs462 (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : AuxStruct302 w Γ) (f : Γ' → Γ)
      (hf : ∀ X : aux_sym_1797 → Γ', AuxNs2909 X → AuxNs2909 fun o => f (X o)) {Λ' e' : ℝ},
      AuxNs462 ξ S Λ' e' → AuxNs462 (ξ.aux_sym_254 f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold aux_sym_297
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563 → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => zmodDef_61 N ch q q' aux_sym_9563 (p.2, zmodDef_294 N ch q q' p.1)
  have hF : ∀ V : aux_sym_1797 → (∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k)) × zmodDef_177 N ch q aux_sym_9563, AuxNs2909 V →
      AuxNs2909 fun o => F (V o) := by
    intro V hV
    have hV' : AuxNs2909 (aux_sym_352 (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := aux_sym_3104.mp hV'
    have hK := of_zmod_lem_113 N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => zmodDef_294 N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => zmodDef_294 N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (zmodDef_294 N ch q q') e) (fun _ _ e => e))
    have hP : AuxNs2909 (aux_sym_352 (fun o => (V o).2) (fun o => zmodDef_294 N ch q q' (V o).1)) :=
      aux_sym_3104.mpr ⟨h2, hK, hI⟩
    exact aux_lem_22114 N ch q q' aux_sym_9563 _ hP
  have hG : AuxNs462 (AuxNs207.push (AuxNs207.nnreal_aux ρ Prod.snd (y.aux_sym_254 F hF))) S (Λ + 2 * ρ) e :=
    AuxNs207.aux_lem_30519 (AuxNs207.of_log_nnreal_lem_14 ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : aux_sym_1797 → ∀ k : σ × Fin N, ZMod (auxDef_9962 N ch q q' k), AuxNs2909 Z →
      (zmodNnrealDef_36 N ch q q' aux_sym_9563 y ρ).Y Z = (AuxNs207.push (AuxNs207.nnreal_aux ρ Prod.snd (y.aux_sym_254 F hF))).Y Z := by
    intro Z aux_sym_5944
    obtain ⟨U, hU, h_step_7259⟩ := aux_lem_9289 (zmodDef_177 N ch q aux_sym_9563) aux_sym_5944.1
    have hZU : AuxNs2909 (aux_sym_352 Z U) := aux_sym_3104.mpr ⟨aux_sym_5944, hU, h_step_7259.symm⟩
    have h_step_37153 : AuxNs2909 (aux_sym_352 U Z) := aux_sym_3104.mpr ⟨hU, aux_sym_5944, h_step_7259⟩
    rw [of_zmod_nnreal_lem_49 N ch q q' aux_sym_9563 y ρ U Z h_step_37153, AuxNs207.aux_eq_lem_14559 _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end aux_sym_10207.AuxNs200.AuxNs710
