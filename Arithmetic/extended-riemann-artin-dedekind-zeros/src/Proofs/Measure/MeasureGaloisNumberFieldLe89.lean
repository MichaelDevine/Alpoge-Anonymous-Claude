module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureGaloisNumberFieldInjective2
public import Proofs.Measure.MeasureGaloisNumberField94
public import Proofs.Measure.MeasureGaloisNumberField225
public import Proofs.Measure.MeasureGaloisNumberFieldLe285
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq2

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_finset_le_lem_23 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.AuxNs4061 k), E.H ≤ H → E.aux_sym_10349 (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.AuxNs1526 (z v)) → (∀ v, ∃ R : ℕ, aux_sym_10033.AuxNs2652 (z v) R) → ∀ b : ℕ, 1 ≤ b →
      aux_decl_102 h E (nnrealDef_59 h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (aux_sym_3844.aux_sym_6360 ((z v).step (a : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        aux_decl_102 h E (nnrealDef_59 h z (2 * b)) (2 * b) := by
  obtain ⟨C, aux_sym_9176, hC⟩ := log_le_lem_228 h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E h_step_15213 hoff z hf hint b hb
  have hfu : ∀ v, h.AuxNs1526 (nnrealDef_59 h z b v) := fun v => AuxNs5629.of_nnreal_lem_226 h (z v) (hf v) _
  have hfz : ∀ v, h.AuxNs1526 (nnrealDef_59 h z (2 * b) v) := fun v => AuxNs5629.of_nnreal_lem_226 h (z v) (hf v) _
  have hwu : h.W.AuxNs457 (aux_decl_228 h (nnrealDef_59 h z b) (2 * b)) :=
    GaloisNumberFieldNs33.aux_lem_5748 h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.AuxNs457 (aux_decl_228 h (nnrealDef_59 h z (2 * b)) (2 * b)) :=
    GaloisNumberFieldNs33.aux_lem_5748 h.toExt _ fun p => (hfz p.1).2 _
  have aux_sym_5024 := hC E h_step_15213 hoff (2 * b) (by omega) (nnrealDef_59 h z (2 * b)) (nnrealDef_59 h z b) hwz hwu
  have hrange := aux_eq_lem_13683 h E hoff (nnrealDef_59 h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact AuxNs5629.aux_lem_25550 h (z v) hR b) hfu
  have hlen := AuxNs5629.finset_sum_le_lem_45 h z b
  rw [hrange] at aux_sym_5024
  push_cast at aux_sym_5024
  have aux_sym_5417 : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [aux_sym_5417] at aux_sym_5024
  have aux_sym_989 : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end aux_sym_10207.AuxNs214.aux_sym_7961
