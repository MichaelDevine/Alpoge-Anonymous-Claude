module
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureDistNs26

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem aux_lem_5285 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h : AuxNs2909 fun o => (A o, X o)) :
    AuxNs2909 fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact aux_sym_1069.aux_lem_17925 h (Equiv.ofBijective _ hf)

theorem of_nnreal_lem_453 {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (aux_sym_1960 θ ξ) (aux_sym_1960 θ y) δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have h_step_37853 := aux_lem_5285 h.1 h_step_34477
  have e1 := AuxNs207.of_nnreal_lem_481 θ ξ y A X h_step_34477
  have e2 := AuxNs207.of_nnreal_lem_481 θ ξ y (fun o => act (A o) (X o)) X h_step_37853
  have aux_sym_7635 := (AuxStruct302.aux_lem_17372 ξ y _ h_step_34477).aux_lem_32935 h_step_34477.1
  have aux_sym_4725 := (AuxStruct302.aux_lem_17372 ξ y _ h_step_37853).aux_lem_32935 h_step_37853.1
  show dist (aux_sym_23 w.A.toAuxStruct53 θ (ξ.Y A) ⊞₂ aux_sym_23 w.A.toAuxStruct53 θ (y.Y X))
      (aux_sym_23 w.A.toAuxStruct53 θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ aux_sym_23 w.A.toAuxStruct53 θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (dist_le_of_nnreal_lem_42 aux_sym_7635 aux_sym_4725 θ).trans (h.2 A X h_step_34477)

end aux_sym_10207.AuxNs207.MeasureDistNs26
