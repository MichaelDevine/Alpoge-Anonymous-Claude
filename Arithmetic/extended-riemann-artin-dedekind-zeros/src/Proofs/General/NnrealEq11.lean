module
public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_13873 {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' h_step_32918 Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ h_step_32918)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D' R' o' ν' lo U' δ' h_step_32918 S Λ' em', I'.y = I.y := by
  refine
    ⟨{ fld_1735 := I.fld_1735
       fld_497 := I.fld_497
       fld_2099 := I.fld_2099
       fld_1798 := I.fld_1798
       y := I.y
       rat := AuxNs207.aux_lem_32701 I.rat hR hD ho
       aux_sym_9458 := I.aux_sym_9458.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => AuxNs207.aux_lem_29511 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := AuxNs207.aux_lem_4921 I.mod hΛ he
       fld_1934 := I.fld_1934 }, rfl⟩
  intro Q _ hQ aux_sym_5417 J
  exact AuxNs207.aux_lem_29511 (I.abv Q hQ (fun α => ⟨(aux_sym_5417 α).1, (aux_sym_5417 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end aux_sym_10207.AuxNs259.AuxNs1498
