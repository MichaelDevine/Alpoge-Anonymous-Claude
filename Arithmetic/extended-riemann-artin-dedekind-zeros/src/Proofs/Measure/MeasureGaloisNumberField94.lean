module

public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureGaloisNumberField59
public import Proofs.Measure.MeasureGaloisNumberFieldExists12
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq2

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_21961 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.AuxNs1526 (z v)) (b : ℕ) : h.W.AuxNs457 (aux_decl_228 h z b) :=
  GaloisNumberFieldNs33.aux_lem_5748 h.toExt _ fun p => (hf p.1).2 _

theorem aux_lem_17421 {k : ℕ} (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.AuxNs1526 (z v)) (b : ℕ) :
    h.W.AuxNs457 (auxDef_7742 h E z b) :=
  AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.comap _ (aux_lem_21961 h z hf b))

theorem aux_eq_lem_13683 {k : ℕ} (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, aux_sym_10033.AuxNs2652 (u v) b) (hf : ∀ v, h.AuxNs1526 (u v)) :
    aux_decl_102 h E u (2 * b) = aux_decl_102 h E u b := by
  obtain ⟨h_step_49491, hV⟩ := AuxNs5982.aux_exists_lem_534 h u b hu
  obtain ⟨aux_sym_777, hG⟩ := AuxNs5982.aux_exists_lem_410 h E h₀ u b hu
  have h_step_12309 := aux_lem_21961 h u hf b
  have aux_sym_3521 := aux_lem_17421 h E u hf b
  unfold aux_decl_102
  rw [hV, hG, h.aux_eq_lem_12706 h_step_49491 _ (AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.bot _) (AuxStruct26.AuxNs457.aux_sym_6126 h_step_12309 (AuxStruct26.AuxNs457.top _))),
    h.aux_eq_lem_12706 aux_sym_777 _ (AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top _) (AuxStruct26.AuxNs457.aux_sym_6126 aux_sym_3521 (AuxStruct26.AuxNs457.bot _))),
    h.aux_eq_lem_4939 _ _ (AuxStruct26.AuxNs457.bot _) (AuxStruct26.AuxNs457.aux_sym_6126 h_step_12309 (AuxStruct26.AuxNs457.top _)), h.aux_eq_lem_4939 _ _ h_step_12309 (AuxStruct26.AuxNs457.top _),
    h.aux_eq_lem_4939 _ _ (AuxStruct26.AuxNs457.top _) (AuxStruct26.AuxNs457.aux_sym_6126 aux_sym_3521 (AuxStruct26.AuxNs457.bot _)), h.aux_eq_lem_4939 _ _ aux_sym_3521 (AuxStruct26.AuxNs457.bot _)]
  simp only [h.aux_eq_zero_lem_958, h.aux_eq_zero_lem_1971]
  ring

end aux_sym_10207.AuxNs214.aux_sym_7961
