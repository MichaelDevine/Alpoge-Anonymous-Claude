module

public import Proofs.Polynomial.PolyMatrixLinearMap7
public import Proofs.Polynomial.PolyMatrixFinset7
public import Proofs.Measure.MeasureMatrixDetEq13

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs5681

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_ne_zero_lem_217 (v : Fin k) : F.aux_sym_8326 v ≠ 0 := by
  unfold AuxNs5834.aux_sym_8326 AuxNs5834.polyFinsetProdDef_3
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem poly_coeff_eq_zero_lem_8 (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.polyFinsetProdDef_3 v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.polyFinsetProdDef_3 v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [AuxNs5834.aux_sym_8326] using aux_ne_zero_lem_217 F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem le_of_poly_lem_50 {b : ℕ} (B : ℕ → AuxNs4727 A.M) {i : ℕ} (hi : i ∈ finsetDef_414 F.aux_sym_7579 b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (PolyMatrixNs27.polyMatrixDef_13 F q i e) ≤ F.auxDef_3948 b B := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [AuxNs5834.auxDef_3948, AuxStruct26.Sub.aux_sym_46]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.fld_1395 v]
    simp [aux_sym_3825, Matrix.det_fin_two]
  have aux_sym_6589 : ((B i).b e).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579) *
      polyMatrixCoeffDef_3 (q v) i i * matrixDef_76 (F.E.g v) i e) ≤ F.aux_sym_8519 b B v := by
    rw [← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195]
    refine le_trans (AuxStruct26.Sub.aux_lem_91 _ (le_trans (AuxStruct26.Sub.aux_lem_91 _
      (aux_sym_9833.le_of_matrix_det_lem_34 (B i) hg i e)) ((B i).aux_lem_29262 hg (q v) i))) ?_
    unfold AuxNs5834.aux_sym_8519 polyMatrixISupDef
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ finsetDef_414 F.aux_sym_7579 b) =>
      ((B i).aux_sym_3864 (F.E.g v) i).map (polyMatrixCoeffDef_3 ((Polynomial.X : ℚ[X]) ^ (2 * F.aux_sym_7579 - i)) i (2 * F.aux_sym_7579))) i hi le_rfl
  exact AuxStruct26.Sub.aux_iff_lem_16.1 aux_sym_6589 (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, by funext j; rfl⟩)

theorem aux_le_lem_2483 {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579) (B : ℕ → AuxNs4727 A.M) {i : ℕ}
    (hi : i ∈ finsetDef_414 F.aux_sym_7579 b) (e : ℕ) :
    ((B i).b e).map (aux_sym_9362 ℚ (lift F (2 * F.aux_sym_7579 - i) e)) ≤ (F.auxDef_3948 b B).map (aux_sym_9362 ℚ F.AuxNs51) := by
  have h_step_51390 : i ≤ 2 * F.aux_sym_7579 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.aux_sym_7579 / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.aux_sym_7579 := Nat.div_mul_cancel h_step_25814
  choose q hq using fun v => poly_coeff_eq_zero_lem_8 F i v
  rw [PolyMatrixNs27.eq_of_poly_coeff_lem_7 F h_step_51390 q hq e, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact AuxStruct26.Sub.aux_lem_91 _ (le_of_poly_lem_50 F B hi q e)

end aux_sym_10207.aux_sym_4778.AuxNs5681
