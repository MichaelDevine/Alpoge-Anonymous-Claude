module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist14
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs3225

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_22173 {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : AuxStruct302 w Γ₁) {R : AuxStruct302 w Γ₂} {y : AuxStruct302 w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (AuxStruct302.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (aux_sym_254 Prod.fst (aux_lem_22755 (Φ := Γ₂)) L) (aux_sym_256 : AuxStruct302 w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [aux_sym_254, AuxStruct302.aux_sym_254, aux_sym_256]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (aux_sym_254 Prod.snd (aux_lem_22134 (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X h_step_34477 => ?_⟩
    have hu : AuxNs2909 fun o => ((A o).2, X o) :=
      aux_lem_24513 (aux_lem_22134 (Φ := Γ₁)) _
        (aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ h_step_34477)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := aux_lem_32163 (aux_lem_398 h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, AuxStruct302.auxDef_12680, aux_sym_256])
  exact aux_lem_29511 h2 (by simp)

end aux_sym_10207.AuxNs200.AuxNs3225
