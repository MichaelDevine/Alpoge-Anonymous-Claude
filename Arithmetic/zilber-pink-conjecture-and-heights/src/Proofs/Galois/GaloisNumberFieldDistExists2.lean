module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldExists22
public import Proofs.Galois.GaloisNumberFieldMatrix34
public import Proofs.Galois.GaloisNumberFieldNnreal22
public import Proofs.Metric.DistLe3
public import Proofs.Galois.GaloisNumberFieldDistEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_368 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.distLogFinsetDef_3 aux_sym_9065 := by
  obtain ⟨C, hC⟩ := AuxNs2229.dist_log_le_lem_23 h
  refine ⟨C, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  intro S₀ R B κ δ J I' h_step_11691 h_step_6298 aux_sym_5952 hB h_step_19483 hR hB0 hκ h_step_9480 hδ h_step_22942
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have h_step_49251 : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have h_step_26853 : AuxNs3783 S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := h_step_6298
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨aux_sym_4990, ⟨h_step_54772, h_step_15499, K, hK, hKI⟩, h_step_6561, h_step_134, aux_sym_2099⟩ :=
    AuxNs2229.dist_le_lem_102
      {u : h.W.M.F | h.AuxNs1526 u ∧ AuxNs3783 u δ (R + 1) ∧ ∃ K : Finset aux_sym_247, aux_sym_1256.AuxNs6681 K u ∧ Disjoint K I'}
      h.aux_decl_136 (fun u hu => h.aux_sym_5700 hu.1) ⟨h_step_11691, h_step_26853, J, aux_sym_5952, h_step_19483.symm⟩ hB hs
  refine ⟨aux_sym_4990, h_step_54772, h_step_15499, ⟨K, hK, hKI⟩, ?_, h_step_6561, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist aux_sym_4990 S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := aux_sym_4990) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC aux_sym_4990 R ((B + 3) / κ) δ K I' h_step_54772 h_step_15499 hK hKI hR h_step_49251 hδ (hinv ▸ h_step_22942)
      (fun u hu1 hu2 hu3 => aux_sym_2099 u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right aux_sym_10160 hl
    nlinarith

end AuxStruct6

end aux_sym_9833.Field
