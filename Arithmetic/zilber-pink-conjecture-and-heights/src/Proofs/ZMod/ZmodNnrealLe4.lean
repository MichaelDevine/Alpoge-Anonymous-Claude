module
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Measure.MeasureZmodDistLe76

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable (w : AuxNs1686)

theorem aux_le_lem_8876 {sc : AuxStruct286} {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q b)
    (aux_sym_2264 : w.AuxNs3805 sc aux_sym_2186 a) (s : ℝ≥0) {Z X : aux_sym_1797 → ZMod q} {U₀ : aux_sym_1797 → ZMod aux_sym_2186} (hZU : AuxNs2909 (aux_sym_352 Z U₀))
    (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4) (h_step_9461 : aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 U₀ ω) ≤ τ₀) :
    s * integralNnrealFinsetDef sc.n b a - 10000 * s * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      aux_sym_6129 (J.Y X) (s • aux_sym_2264.Y U₀ ⊞₂ s • aux_sym_9505 w.A.toAuxStruct53 Z) := by
  rw [← AuxNs3948.aux_sym_7451, AuxNs3948.eq_of_nnreal_lem_359]
  have key := w.le_of_nnreal_lem_51 J aux_sym_2264 hZU hX h_step_13602 h_step_9461
  have hφ : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.aux_sym_1729.le hφ)
  calc (s : ℝ) * integralNnrealFinsetDef sc.n b a - 10000 * s * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (integralNnrealFinsetDef sc.n b a - 1000 * √sc.T * (sc.e + aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * aux_sym_6129 (J.Y X) (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) := mul_le_mul_of_nonneg_left key s.2

end aux_sym_9833
