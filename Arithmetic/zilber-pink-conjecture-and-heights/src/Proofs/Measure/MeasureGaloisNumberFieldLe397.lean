module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureDistNnreal21
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureIntegrableIntegralLe53

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_lem_76 (w : AuxNs1686 L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.AuxNs1526 u ∧ auxDef_4865 u δ R' ∧ w.aux_decl_136 u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.aux_sym_181| ≤ 2 * δ ∧
      AuxNs751 (2 * δ) u y := by
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
  obtain ⟨θ, ⟨h_step_54337, h_step_45155⟩, hD⟩ := w.aux_lem_9704 h.fin hδ
  have aux_sym_5024 : ∀ a, ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨h_step_31306, h_step_39470⟩ := h.fin
  obtain ⟨hyT, h_step_17361⟩ := h.range
  have hdist : dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y ≤ 2 * δ := by
    have hr := aux_sym_6440.dist_le_lem_299 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y
        ≤ dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) (y.aux_decl_82 δ θ hδ) + dist (y.aux_decl_82 δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.aux_decl_82 δ θ hδ) := by
          rw [aux_sym_6440.dist_eq_lem_42 hm, dist_comm (y.aux_decl_82 δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg h_step_54337]
          exact add_le_add h_step_45155.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ), ⟨h_step_31306.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (aux_sym_5024 a).symm⟩
  · rw [aux_sym_5024 a]
    exact h_step_39470 _
  · rw [aux_sym_5024 a, aux_sym_5024 (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [aux_sym_5024]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [aux_sym_5024]
    exact h_step_17361 _ (by linarith [hlo a])
  · have e := w.eq_of_nnreal_lem_178 1 (-θ) (y.aux_decl_82 δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := aux_sym_6440.dist_le_lem_339 hm ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [aux_sym_5024 a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end aux_sym_9833.Field.AuxNs305
