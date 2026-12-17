module
public import Proofs.Measure.MeasureGaloisNumberField298
import Proofs.Measure.MeasureGaloisNumberFieldEq137
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs189

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}

theorem aux_eq_lem_10695 (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) (v : C) :
    S.E.aux_sym_7528 S.E.Y ⊞₂ S.E.aux_sym_7528 (fun o => (S.E.aux_sym_3073 v o, S.E.aux_sym_7877.T₀ o)) = w.auxDef_6224 p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.fld_2483, ← S.aux_sym_8968] at hB
  obtain ⟨hX, h_step_26140, h_step_46679⟩ := aux_sym_3104.1 S.E.aux_sym_7877.aux_sym_4795
  obtain ⟨aux_sym_4786, -, h_step_52270⟩ := aux_sym_3104.1 h_step_26140
  have hE : AuxNs2909 (aux_sym_352 S.E.aux_sym_7877.X S.E.aux_sym_7877.T₀) := aux_sym_3104.2 ⟨hX, aux_sym_4786, h_step_46679.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 _ _)⟩
  have h_step_39612 : Indep (aux_sym_352 S.E.aux_sym_7877.X S.E.aux_sym_7877.T₀) S.E.aux_sym_7877.T₁ := (Indep.aux_lem_58 h_step_46679 h_step_52270).1
  have h_step_38122 : Indep (aux_sym_352 S.E.aux_sym_7877.X S.E.aux_sym_7877.T₀) S.E.Y :=
    h_step_39612.mono (aux_sym_1069.aux_lem_22342 _) (S.E.aux_sym_7877.fld_1194 ())
  obtain ⟨-, h_step_45126⟩ := Indep.aux_sym_4519 hE h_step_38122 fun y =>
    Equiv.prodCongr (Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) N (S.E.ul v * aux_sym_1850 (w.aux_decl_33 1) y))) (Equiv.refl h_step_41925)
  have hind : Indep S.E.Y (aux_sym_352 (S.E.aux_sym_3073 v) S.E.aux_sym_7877.T₀) := h_step_45126.symm
  have h_step_16059 := (aux_sym_9780 (W := w.A.res p.1.P) hind).1
  have hc : aux_sym_9505 (w.A.res p.1.P) (aux_sym_352 S.E.Y (aux_sym_352 (S.E.aux_sym_3073 v) S.E.aux_sym_7877.T₀)) =
      aux_sym_9505 (w.A.res p.1.P) fun o => (S.E.aux_sym_7877.X o, S.E.aux_sym_7877.T₀ o, S.E.Y o) := by
    apply aux_eq_lem_12077
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [aux_sym_352, aux_sym_2505.aux_sym_3073, AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, h1, h2, h3]
    · intro o o' h
      simp only [aux_sym_352, Prod.mk.injEq] at h
      obtain ⟨hY, h_step_12402, hT⟩ := h
      simp only [aux_sym_2505.aux_sym_3073, AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, auxDef_3892, hY] at h_step_12402
      simp only [add_left_inj] at h_step_12402
      simp only [h_step_12402, hT, hY]
  have hr : w.auxDef_6224 p (S.B.top w.W) = aux_sym_9505 (w.A.res p.1.P) fun o => (S.E.aux_sym_7877.X o, S.E.aux_sym_7877.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact aux_eq_lem_6944 w.toAuxStruct6 p hB.aux_decl_367
  rw [hr, ← hc, h_step_16059]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs189
