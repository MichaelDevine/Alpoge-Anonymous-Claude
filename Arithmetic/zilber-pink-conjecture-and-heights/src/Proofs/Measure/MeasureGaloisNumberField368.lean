module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Measure.MeasureIntegralMatrixEq5
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4158
namespace MeasureGaloisNs106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

def detDef_18 (E : h.AuxNs4061 k) (R : Fin k → ℕ) (hR : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R v)) : aux_sym_10033.AuxStruct29 h.W.M k where
  g := E.g
  det := E.det
  aux_sym_6434 := E.aux_sym_6434
  z := E.z
  R := R
  int := hR

theorem aux_eq_lem_10750 (E : h.AuxNs4061 k) (R : Fin k → ℕ) (hR : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (R v))
    (h₀ : E.aux_sym_10349 (0, 1)) : (detDef_18 E R hR).aux_sym_347 (0, 1) = E.aux_sym_347 (0, 1) := by
  have h₀' : (detDef_18 E R hR).aux_sym_10349 (0, 1) := h₀
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀', ← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h₀]
  have key := aux_sym_10033.sum_eq_lem_482 E.toAuxStruct29 (detDef_18 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [detDef_18]⟩) (fun v => by simp [detDef_18])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem aux_eq_lem_9376 (E : h.AuxNs4061 k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (n * s v)) (e : ℕ) :
    (detDef_18 E (fun v => n * s v) hR).aux_decl_973 e = iInfDef_7 E s n e := by
  simp only [aux_sym_10033.AuxStruct29.aux_decl_973, iInfDef_7, auxDef_3330, detDef_18]
  push_cast
  rfl

theorem sum_lem_198 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (n * s v)) (j : ℕ) :
    (E.aux_sym_347 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (j + 1)) (iInfDef_7 E s n (j + 1)) := by
  have h₀' : (detDef_18 E (fun v => n * s v) hR).aux_sym_10349 (0, 1) := h₀
  have key := AuxNs6798.aux_eq_lem_7220 (detDef_18 E (fun v => n * s v) hR) h₀' j
  rw [aux_eq_lem_10750 E _ hR h₀, aux_eq_lem_9376] at key
  have h_step_10213 : ((detDef_18 E (fun v => n * s v) hR).aux_sym_5734 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_18, Finset.mul_sum]
  rw [h_step_10213] at key
  exact key

end MeasureGaloisNs106
end AuxNs4158
end aux_sym_9833.Field
