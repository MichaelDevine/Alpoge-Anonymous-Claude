module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Matrix.MatrixLogNnreal2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs120

open Classical in
def matrixDef_244 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem eq_zero_of_matrix_ring_hom_lem_2 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (aux_sym_10033.aux_sym_283 (matrixDef_244 f g)).1 + f (g 0 1) * (aux_sym_10033.aux_sym_283 (matrixDef_244 f g)).2 = 0 := by
  unfold matrixDef_244
  split_ifs with h
  · simp [aux_sym_10033.aux_sym_283, h]
  · simp only [aux_sym_10033.aux_sym_283, OnePoint.elim_some]
    field_simp
    ring

theorem eq_zero_of_matrix_ring_hom_lem {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra aux_sym_8036
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left aux_sym_8036
  · exact (mul_eq_zero.1 h2).resolve_left aux_sym_8036

theorem injective_of_matrix_lem_4 {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) :
    Function.Injective fun v => matrixDef_244 (algebraMap (𝓞 L) L) (aux_sym_9587 v) := by
  intro v v' h_step_51869
  by_contra aux_sym_8036
  apply hap aux_sym_8036
  have hw := eq_zero_of_matrix_ring_hom_lem_2 (algebraMap (𝓞 L) L) (aux_sym_9587 v')
  rw [← show matrixDef_244 (algebraMap (𝓞 L) L) (aux_sym_9587 v) = matrixDef_244 (algebraMap (𝓞 L) L) (aux_sym_9587 v') from h_step_51869] at hw
  have := eq_zero_of_matrix_ring_hom_lem (algebraMap (𝓞 L) L) (aux_sym_10033.aux_ne_zero_lem_515 _) (eq_zero_of_matrix_ring_hom_lem_2 _ (aux_sym_9587 v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end GaloisNumberFieldNs120

end aux_sym_9833.Field.AuxNs305
