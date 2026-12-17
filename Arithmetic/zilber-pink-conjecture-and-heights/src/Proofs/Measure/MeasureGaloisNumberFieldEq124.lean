module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Galois.GaloisNumberFieldMatrixLe24
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Matrix.MatrixEnnrealCardLe2
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Polynomial.PolyMatrixDetEq23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4812
open AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem eq_of_matrix_det_lem_72 (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    aux_sym_10033.matrixDef_277 g e * aux_sym_10033.matrixDef_277 g⁻¹ e = 1 := by
  rw [← aux_sym_10033.eq_of_matrix_lem_552, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), aux_sym_10033.matrix_eq_lem_212]

theorem det_ne_zero_lem_35 (E : h.AuxNs4061 k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem aux_le_lem_1822 (E : h.AuxNs4061 k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : AuxStruct26.Sub.pow (Fin e) U ≤ auxDef_3330 E v a e := by
  rw [← AuxStruct26.Sub.aux_eq_lem_240 (eq_of_matrix_det_lem_72 (E.g v) (det_ne_zero_lem_35 E v) e) U]
  refine AuxStruct26.Sub.aux_lem_91 _ ?_
  rw [← aux_sym_10033.AuxNs1519.aux_lem_13448]
  exact aux_sym_10033.aux_le_lem_1151 hU

theorem sum_le_lem_89 (E : h.AuxNs4061 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.AuxStruct61 E s W) (n : ℤ) :
    AuxStruct26.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (iInfDef_7 E s n (2 * ∑ v, s v + 1)).aux_sym_6126
        (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [AuxStruct26.Sub.aux_eq_lem_568]
  refine AuxStruct26.Sub.aux_le_lem_2000 (le_iInf fun v => aux_le_lem_1822 E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← aux_sym_10033.AuxNs1519.aux_lem_13448]
    refine aux_sym_10033.aux_le_lem_1151 fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end AuxNs4812
end aux_sym_9833.Field
