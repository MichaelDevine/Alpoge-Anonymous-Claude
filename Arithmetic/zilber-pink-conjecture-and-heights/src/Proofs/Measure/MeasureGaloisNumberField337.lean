module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Galois.GaloisNumberFieldPolyIff2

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
namespace MeasureGaloisNs220
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem sum_lem_49 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.AuxStruct61 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) (e + ∑ v, s v)) (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) =
      AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : L), (1 : L)) e) (iInfDef_7 E s n e) := by
  have he0 : 0 < e := by omega
  have aux_sym_6804 : 0 < e + ∑ v, s v := by omega
  have hc := AuxNs5904.coeff_ne_zero_lem_3 E h₀ (s := s)
  apply le_antisymm
  · rw [← AuxNs5904.sum_lem_258 E h₀ hW n he, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro z hz
    rw [AuxStruct26.Sub.aux_iff_lem_1132] at hz
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10662, AuxNs5904.sum_lem_245, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [AuxNs5904.aux_eq_lem_3071 aux_sym_6804, AuxNs5904.coeff_eq_of_poly_lem_72 _ he0 aux_sym_6804]
      refine AuxStruct26.Sub.aux_sym_206.2 ⟨(AuxNs5904.polyProdDef_13 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, AuxNs5904.aux_eq_lem_3071 he0]
      funext u
      simp
    · have hy := AuxNs5904.aux_mem_lem_1798 E hW n p ((aux_sym_10033.aux_iff_lem_857 _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((aux_sym_9833.AuxNs4795.auxDef_6335 s e (AuxNs5904.auxDef_5831 E) p).coeff 0)
        (AuxStruct26.Sub.aux_iff_lem_16.1 (AuxNs5904.le_of_sum_lem_15 E h₀ hW n he) hy)
      rw [AuxNs5904.aux_eq_lem_3071 aux_sym_6804]
      convert hm using 1
      funext u
      simp [AuxNs5904.polyCoeffDef_4]
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem]
    have h1 := hx
    rw [← AuxNs5904.sum_lem_180 E s n e] at h1
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨((AuxNs5904.polyProdDef_13 E s).coeff 0)⁻¹ •
        aux_sym_47 h.W.M.W (aux_sym_10033.polyMatrixCoeffDef_3 (AuxNs5904.polyProdDef_13 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (AuxStruct26.Sub.iff_of_matrix_lem.1 h1), ?_⟩
    rw [map_smul, AuxNs5904.aux_eq_lem_3071 aux_sym_6804, AuxNs5904.aux_eq_lem_3071 he0,
      AuxNs5904.coeff_eq_of_poly_lem_72 _ he0 aux_sym_6804]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end MeasureGaloisNs220
end AuxNs4158
end aux_sym_9833.Field
