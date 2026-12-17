module
public import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Measure.MeasureIntegrableIntegral102
import Proofs.Measure.MeasurableMeasureIntegralEq48
import Proofs.Measure.MeasurableMeasureIntegrableEq50

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace GaloisNumberFieldNs55
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem dist_le_of_finset_lem_3 {y : h.W.M.F} {R R' δ : ℝ} {I : Finset aux_sym_247} (hδ : 0 < δ) (hy : h.AuxNs1526 y)
    (hR : aux_sym_740 y R) (hR' : R + 2 * δ ≤ R') (hI : AuxNs6681 I y) :
    ∃ w : h.W.M.F, h.AuxNs1526 w ∧ AuxNs3783 w δ R' ∧ AuxNs6681 I w ∧ h.aux_decl_136 w ≤ h.aux_decl_136 y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.aux_lem_9704 hy hδ
  have hm : aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  have hW : y.AuxNs381 R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := aux_sym_6440.aux_lem_19094 hδ hW hθ
  have hfin : h.AuxNs1526 ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) := by
    simpa using h.aux_lem_6378 1 (-θ) (h.aux_lem_24330 hδ hy)
  refine ⟨(y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ), hfin, hM.aux_lem_11740 hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.aux_eq_lem_22] at e ⊢
    rw [h.W.aux_eq_lem_2644]
    congr 1
    ext1
    funext a
    rw [h.W.aux_sym_4406, aux_sym_6440.aux_eq_lem_12189, ← h.W.aux_sym_4406, e]
  · have e := h.eq_of_nnreal_lem_178 1 (-θ) (y.aux_decl_82 δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := AuxNs6010.dist_le_lem_103 (y.aux_decl_82 δ θ hδ) (-θ) 0
    have d2 := aux_sym_6440.dist_le_lem_299 hδ y (θ := θ)
    rw [aux_sym_6440.aux_eq_lem_6083, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) (y.aux_decl_82 δ θ hδ) y
    rw [dist_comm (y.aux_decl_82 δ θ hδ) y] at this
    have h_step_23956 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end GaloisNumberFieldNs55

end aux_sym_9833.Field
