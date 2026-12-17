module
public import Proofs.Measure.MeasureGaloisNumberField380
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.General.AuxEqLemmas43
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureMatrixDet34
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero52

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dist_log_eq_zero_of_matrix_lem_3 (w : AuxNs1686 L) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.AuxStruct101 ω)
    (hc : w.aux_sym_9065 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, aux_sym_9587 v 0 0 * (p.1 : 𝓞 L) + aux_sym_9587 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (h_step_38948 : 1 ≤ Hn) (aux_sym_5417 : Real.log Hn ≤ S) (h_step_43670 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.aux_sym_9065 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.AuxNs6603 δ fun P => ∀ hP : P ∈ w.aux_sym_5458, ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
        (∀ v, matrixRingHomDef_4 (w.ι P hP) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
        (aux_sym_10033.aux_sym_283 s).1 * (p.2 : aux_sym_7243 P) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : aux_sym_7243 P) → ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
          dist (w.aux_sym_27 P x) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).aux_sym_181| := by
  exact AuxNs3091.dist_log_eq_zero_of_number_field_lem w ω hS hω hc hδ hδ₁ aux_sym_9587 aux_sym_6395 hap hH hp hoff h_step_38948 aux_sym_5417 h_step_43670 hy hρ hB
    hΛ

end aux_sym_9833.Field.AuxNs305
