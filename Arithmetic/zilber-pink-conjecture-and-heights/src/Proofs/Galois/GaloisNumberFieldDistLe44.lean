module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Galois.GaloisNumberFieldDistLe42
public import Proofs.Galois.GaloisNumberFieldDistLe35
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem dist_log_le_lem_25 {aux_sym_9065 : ℝ} {m0 : ℕ} (hL : AuxNs263 h aux_sym_9065 m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset aux_sym_247}
    (hy : h.IsRat y R B) (hI : AuxNs6681 I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset aux_sym_247), Disjoint J I₀ ∧ h.AuxNs1526 y' ∧ AuxNs3783 y' δ (aux_sym_9065 * R + 2) ∧
      AuxNs6681 (I ∪ J) y' ∧ aux_sym_2804 (aux_sym_10645 y') ≤ 3 * δ ∧ dist y' y ≤ aux_sym_9065 * aux_sym_2804 (aux_sym_10645 y) + 3 * δ ∧
      h.aux_decl_136 y' ≤ B + aux_sym_9065 * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.AuxNs3, h.aux_sym_7532 ν y' ≤ h.aux_sym_7532 ν y + aux_sym_9065 * R * Real.log (2 * R / δ) +
        (aux_sym_9065 * aux_sym_2804 (aux_sym_10645 y) + 3 * δ) * h.distSumDef ν := by
  obtain ⟨y₁, J, aux_sym_5952, hI₁, hr₁, hd₁, hp₁, h_step_41229⟩ := hL.fld_834 y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, h_step_35565, h_step_43837, hwI, h_step_16362, h_step_40688⟩ :=
    GaloisNumberFieldNs55.dist_le_of_finset_lem_3 h.toExt (R' := aux_sym_9065 * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, aux_sym_5952, h_step_35565, h_step_43837, hwI, ?_, ?_, ?_, ?_⟩
  · have := AuxNs5947.aux_le_lem_2125 w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact h_step_16362.trans this
  · intro ν
    have aux_sym_1270 := aux_le_lem_9430 h ν
    have hb := dist_le_lem_314 h ν w y₁
    have h_step_10580 : h.aux_sym_7532 ν w = h.aux_decl_136 w - aux_sym_2836 ν w := rfl
    have h_step_12033 : h.aux_sym_7532 ν y₁ = h.aux_decl_136 y₁ - aux_sym_2836 ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.distSumDef ν ≤ 2 * δ * h.distSumDef ν :=
      mul_le_mul_of_nonneg_right h_step_40688 aux_sym_1270
    have h2 : dist y₁ y * h.distSumDef ν ≤ (aux_sym_9065 * aux_sym_2804 (aux_sym_10645 y) + δ) * h.distSumDef ν :=
      mul_le_mul_of_nonneg_right hd₁ aux_sym_1270
    have h3 := h_step_41229 ν
    rw [h_step_10580]
    nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs3481
