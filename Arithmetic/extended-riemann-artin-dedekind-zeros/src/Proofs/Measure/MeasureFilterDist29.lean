module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs685

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_26119 {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {h_step_36240 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_step_36240 a d) (hsnd : ∀ p d, (act p d).2 = h_step_36240 p.2 d)
    {y : AuxStruct302 w (Φ × Γ)} {z : AuxStruct302 w Δ} {δ : ℝ} (h : Le act y z δ) : Le h_step_36240 (AuxStruct302.proj y) z δ := by
  have h₁ := AuxNs207.aux_lem_17874 h (Equiv.prodComm Γ Φ)
  have h₂ := AuxNs207.aux_lem_14883 h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : AuxNs207.aux_sym_7087 (AuxNs207.push (AuxNs207.aux_sym_254 (Equiv.prodComm Γ Φ) (AuxNs207.aux_lem_18682 _) y))
      (AuxStruct302.proj y) 0 := by
    intro A _
    show dist (AuxNs207.auxDef_1542 _ A) (AuxStruct302.aux_sym_7293 y A) ≤ 0
    unfold AuxNs207.auxDef_1542
    split_ifs with hU
    · have hs : AuxNs2909 (aux_sym_352 hU.choose A) := by
        simpa [aux_sym_352] using
          AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [AuxStruct302.aux_eq_lem_9817 y hU.choose A hs]
      have h_step_55675 : (fun o => (Equiv.prodComm Γ Φ) (aux_sym_352 A hU.choose o)) = aux_sym_352 hU.choose A := by
        funext o
        simp [aux_sym_352]
      show dist (aux_decl_921 A (y.Y fun o => (Equiv.prodComm Γ Φ) (aux_sym_352 A hU.choose o))) _ ≤ 0
      rw [h_step_55675, dist_self]
    · have hC : ¬ ∃ C : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [aux_sym_352] using
          AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold AuxStruct302.aux_sym_7293
      rw [dif_neg hC]
      simp
  have h₃ := AuxNs207.aux_lem_9056 h₂ hn
  rwa [mul_zero, add_zero] at h₃

end aux_sym_10207.Filter.AuxNs685
