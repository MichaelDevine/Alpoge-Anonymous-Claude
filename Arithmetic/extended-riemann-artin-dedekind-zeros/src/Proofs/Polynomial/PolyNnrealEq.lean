module

public import Proofs.Matrix.MatrixDetNnrealEq
public import Proofs.Polynomial.PolyMatrixLog
import Proofs.Measure.MeasurePolyMatrixEq22
import Proofs.Polynomial.PolyMatrixFinset9

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

open Polynomial in
theorem poly_eq_lem_29 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (v : Fin k) (aux_sym_6589 : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : ℚ[X]) m e) (auxDef_3330 E v a e) = auxDef_3330 E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [aux_sym_10033.AuxNs777.aux_sym_7607]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← aux_sym_10033.AuxNs777.eq_of_poly_lem_68 (X ^ i) hp, ← AuxStruct26.Sub.aux_eq_lem_255,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : aux_sym_10033.polyMatrixCoeffDef_3 (X : ℚ[X]) m (m + 1) = aux_sym_10033.auxDef_4167 (1 : ℚ) 0 m := by
      rw [aux_sym_10033.aux_sym_1805]; simp
    rw [hl]
    exact aux_eq_lem_7821 E v a m (by simpa using aux_sym_6589)

open Polynomial in
theorem aux_eq_lem_2027 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : auxDef_1284 i (iInfDef_7 E s n e) = iInfDef_7 E s n (e - i) := by
  have hc : aux_sym_9362 ℚ (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : ℤ[X]) (e - i) e) = aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : ℚ[X]) (e - i) e := by
    change (aux_sym_10033.polyMatrixCoeffDef_3 (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [aux_sym_10033.eq_of_poly_ring_hom_lem_10]
    simp
  unfold auxDef_1284 iInfDef_7
  rw [hc, aux_sym_3844.i_inf_eq_lem]
  refine iInf_congr fun v => ?_
  have aux_sym_6589 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378] using this
  exact poly_eq_lem_29 E v aux_sym_6589 _ i (e - i) e (Nat.sub_add_cancel hi)

end aux_sym_9833
