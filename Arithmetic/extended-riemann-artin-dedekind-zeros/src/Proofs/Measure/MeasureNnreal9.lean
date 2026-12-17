module
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureNnrealNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem of_nnreal_lem_229 {Θ aux_sym_2771 : Type} [Fintype Θ] [Fintype aux_sym_2771] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → aux_sym_2771)
    (b : aux_sym_2771 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ)) (nnreal_aux ρ ψ (aux_sym_256 : AuxStruct302 w Δ)) 0 := by
  refine ⟨hact, fun A X h_step_34477 => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have h_step_37853 : AuxNs2909 (aux_sym_352 (fun o => act (A o) (X o)) X) :=
    AuxNs2909.comp h_step_34477 (aux_lem_18682 (Equiv.ofBijective _ hg))
  have hI : Indep A X := (aux_sym_3104.1 h_step_34477).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (aux_sym_3104.1 h_step_37853).2.2
  have aux_sym_5952 : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [aux_sym_352, hφ, h1, h2]
    · simp only [aux_sym_352, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (act (A o) (X o))) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => ψ (X o)) =
      aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (A o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => ψ (X o)) := by
    rw [← (aux_sym_9780 aux_sym_5952).1, ← (aux_sym_9780 hJ').1, hC]
  simp only [nnreal_aux, aux_sym_256, aux_sym_10020.aux_sym_3680]
  rw [← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451, key, dist_self]

end aux_sym_10207.AuxNs207.MeasureNnrealNs3
