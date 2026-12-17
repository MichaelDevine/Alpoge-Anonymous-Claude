module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6500
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem alg_hom_lem_217 {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a)
    (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {Y : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hY : AuxNs2909 Y) :
    w.AuxNs6522 (AuxStruct286.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.algHomDef_175 1 X, w.algHomDef_175 1 Y] (R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q' Y) := by
  haveI aux_sym_5010 : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let aux_sym_10491 : ∀ i : Fin 2, aux_sym_1797 → aux_sym_8728 w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => aux_sym_1797 → aux_sym_8728 w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => aux_sym_1797 → aux_sym_8728 w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.aux_sym_5686
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.fld_2934 (ν := Fin 2) m ![a, a'] ![q, q'] aux_sym_10491 (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have h_step_3006 : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_step_18435 : (fun i => w.algHomDef_175 1 (aux_sym_10491 i)) = ![w.algHomDef_175 1 X, w.algHomDef_175 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have aux_sym_903 : aux_sym_4518 Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.aux_sym_3555 (![a, a'] i) (![q, q'] i) (aux_sym_10491 i)) =
      R.aux_sym_3555 a q X ⊞₂ R.aux_sym_3555 a' q' Y := by
    rw [AuxNs2796.finset_eq_lem_94]
    simp only [one_smul]
    rfl
  rw [h_step_3006, h_step_18435, aux_sym_903] at h
  exact h

end aux_sym_10207.AuxNs205.AuxNs6500
