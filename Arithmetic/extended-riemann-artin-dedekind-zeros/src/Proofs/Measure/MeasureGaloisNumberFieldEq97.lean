module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.MeasureGaloisNs75
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p}

theorem aux_eq_lem_2462 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) :
    ∃ B : aux_sym_788, B.Is (fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o)) ∧
      aux_sym_6440.aux_sym_9799 (S.aux_sym_27 (B.top w.W)) (S.aux_sym_27 (B.aux_sym_191 w.W)) ∧
      ∀ v, D.aux_sym_7528 D.Y ⊞₂ D.aux_sym_7528 (fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o)) = S.aux_sym_27 (B.top w.W) := by
  classical
  have h_step_1663 := D.aux_sym_7877.aux_sym_4795
  have hE : AuxNs2909 (aux_sym_352 (fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o)) D.aux_sym_7877.T₁) :=
    aux_sym_1069.aux_lem_17925 h_step_1663 (Equiv.prodAssoc (aux_sym_8728 w.D N) h_step_41925 h_step_39495).symm
  obtain ⟨h_step_4308, -, hind⟩ := aux_sym_3104.1 hE
  have h_step_21911 : AuxNs2909 D.Y := D.aux_sym_7877.fld_499 (.inr ())
  have h_step_18542 : aux_sym_4249.aux_sym_1256.Indep (fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.aux_sym_7877.fld_1194 ())
  have hP : AuxNs2909 (aux_sym_352 (fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o)) D.Y) := aux_sym_3104.2 ⟨h_step_4308, h_step_21911, h_step_18542⟩
  have hT : AuxNs2909 fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o) :=
    aux_sym_1069.aux_lem_17925 hP (Equiv.prodAssoc (aux_sym_8728 w.D N) h_step_41925 (aux_sym_8728 w.D (aux_sym_4014 (.inr ()))))
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hT (AuxNs325.aux_lem_29309 hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using aux_sym_10207.AuxNs2966.of_nnreal_lem_53 S B 1
  · intro v
    let e : aux_sym_8728 w.D (aux_sym_4014 (.inr ())) → (aux_sym_8728 w.D N × h_step_41925) ≃ (aux_sym_8728 w.D N × h_step_41925) := fun y =>
      (Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) N (D.ul v * aux_sym_1850 (w.aux_decl_33 1) y))).prodCongr (Equiv.refl h_step_41925)
    obtain ⟨h_step_22935, h_step_1174⟩ := Indep.aux_sym_4519 h_step_4308 h_step_18542 e
    have hV : (fun o => e (D.Y o) (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o)) = fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o) := by
      funext o
      simp [e, aux_sym_2505.aux_sym_3073, AuxNs1686.auxDef_6287, auxDef_3892]
    rw [hV] at h_step_22935 h_step_1174
    have h_step_14264 : AuxNs2909 (aux_sym_352 D.Y fun o => (D.aux_sym_3073 v o, D.aux_sym_7877.T₀ o)) := aux_sym_3104.2 ⟨h_step_21911, h_step_22935, h_step_1174.symm⟩
    rw [← (aux_sym_10207.AuxNs2966.aux_eq_zero_lem_1051 S h_step_14264).1]
    show S.aux_sym_27 (aux_sym_9505 w.toAuxStruct6.W _) = S.aux_sym_27 (B.top w.W)
    rw [aux_sym_788.Is.top hB]
    congr 1
    apply aux_eq_lem_12077
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [aux_sym_352, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [aux_sym_2505.aux_sym_3073, AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, auxDef_3892, hX, hY]
    · intro o o' h
      simp only [aux_sym_352, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [aux_sym_2505.aux_sym_3073, AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, auxDef_3892, hY] at hX
      exact (add_right_cancel hX : D.aux_sym_7877.X o = D.aux_sym_7877.X o')

end aux_sym_10207.AuxNs316.MeasureGaloisNs75
