module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Measure.MeasureGaloisNumberField368
public import Proofs.Measure.MeasureGaloisNumberField337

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
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem sum_le_lem_250 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.AuxStruct61 E s W) {N : ℕ} (hN : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) e) (iInfDef_7 E s ((N : ℤ) - t) e) =
        (E.aux_sym_347 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (MeasureGaloisNs106.sum_lem_198 E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have aux_sym_6589 := MeasureGaloisNs220.sum_lem_49 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at aux_sym_6589
    rw [← aux_sym_6589, ih (by omega)]
    congr 1
    push_cast
    ring

end AuxNs4158
end aux_sym_9833.Field
