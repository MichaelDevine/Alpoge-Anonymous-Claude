module
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Measure.MeasureGaloisNumberFieldLe347
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Topology.FilterContinuousDistEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem aux_le_lem_8876 {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q b) (hc : w.aux_sym_9065 ≤ sc.T) (aux_sym_2264 : w.AuxNs3805 sc β aux_sym_2186 a) (s : ℝ≥0) {Z X : aux_sym_1797 → aux_sym_8728 w.D q}
    {U₀ : aux_sym_1797 → aux_sym_8728 w.D aux_sym_2186} (hZU : AuxNs2909 (aux_sym_352 Z U₀)) (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (h_step_9461 : aux_sym_297 (fun o => w.algHomDef_175 β X o ≠ w.algHomDef_175 β Z o + w.algHomDef_175 β U₀ o) ≤ τ₀) :
    s * integralNnrealFinsetDef sc.n b a - 10000 * s * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      aux_sym_6129 (J.Y X) (s • aux_sym_2264.Y U₀ ⊞₂ s • aux_sym_9505 w.W Z) := by
  rw [← AuxNs3948.aux_sym_7451, AuxNs3948.eq_of_nnreal_lem_359]
  have key := w.le_of_nnreal_lem_51 J hc aux_sym_2264 hZU hX h_step_13602 h_step_9461
  have hφ : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.aux_sym_1729.le hφ)
  calc (s : ℝ) * integralNnrealFinsetDef sc.n b a - 10000 * s * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (integralNnrealFinsetDef sc.n b a - 1000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * aux_sym_6129 (J.Y X) (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) := mul_le_mul_of_nonneg_left key s.2

end aux_sym_9833.Field.AuxNs305
