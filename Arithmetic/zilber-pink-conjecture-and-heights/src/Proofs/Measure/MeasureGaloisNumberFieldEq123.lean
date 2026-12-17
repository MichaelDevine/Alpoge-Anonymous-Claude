module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Matrix.MatrixDetFinset21
import Proofs.Measure.MeasurePolyMatrixEq22
import Proofs.Polynomial.PolyMatrixFinset9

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
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem aux_eq_lem_7226 (E : h.AuxNs4061 k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (aux_sym_8036 : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.auxDef_4167 α β e) (auxDef_3330 E v a (e + 1)) = auxDef_3330 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have aux_sym_7858 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [aux_sym_7858]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm aux_sym_8036))
  show AuxStruct26.Sub.aux_sym_254 _ (AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) (e + 1)) (auxDef_11922 (E.z v) a (e + 1))) =
    AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (auxDef_11922 (E.z v) a e)
  rw [of_matrix_det_lem_59 hg, aux_eq_lem_13957 _ _ _ _ hb]

open Polynomial in
theorem poly_eq_lem_76 (E : h.AuxNs4061 k) (v : Fin k) (aux_sym_6589 : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : L[X]) m e) (auxDef_3330 E v a e) = auxDef_3330 E v a m := by
  induction i with
  | zero =>
    intro m e h_step_2717
    subst h_step_2717
    simp [aux_sym_10033.AuxNs777.aux_sym_7607]
  | succ i ih =>
    intro m e h_step_2717
    subst h_step_2717
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← aux_sym_10033.AuxNs777.eq_of_poly_lem_68 (X ^ i) hp, ← AuxStruct26.Sub.aux_eq_lem_255,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : aux_sym_10033.polyMatrixCoeffDef_3 (X : L[X]) m (m + 1) = aux_sym_10033.auxDef_4167 (1 : L) 0 m := by
      rw [aux_sym_10033.aux_sym_1805]; simp
    rw [hl]
    exact aux_eq_lem_7226 E v a m (by simpa using aux_sym_6589)

open Polynomial in
theorem aux_eq_lem_2027 (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    auxDef_1284 h i (iInfDef_7 E s n e) = iInfDef_7 E s n (e - i) := by
  have hc : (toF (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : L[X]) (e - i) e := by
    change (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [aux_sym_10033.eq_of_poly_ring_hom_lem_10]
    simp
  unfold auxDef_1284 iInfDef_7
  rw [hc, aux_sym_3844.i_inf_eq_lem]
  refine iInf_congr fun v => ?_
  have aux_sym_6589 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378] using this
  exact poly_eq_lem_76 E v aux_sym_6589 _ i (e - i) e (Nat.sub_add_cancel hi)

end AuxNs4158
end aux_sym_9833.Field
