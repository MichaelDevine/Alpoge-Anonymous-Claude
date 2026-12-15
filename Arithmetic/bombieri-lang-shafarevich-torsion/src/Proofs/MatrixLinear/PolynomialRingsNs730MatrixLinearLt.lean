module
public import Proofs.WittSubspace.PolynomialRingsNs730AlgebraDetSumEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
open MvPolynomial Matrix Arithmetic2.PolynomialRingsNs260

public theorem matrix_linear_lt_lem_466 : IsMatrixDetSumNePred := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.prop_fld_1078]; exact h
  let h_step_hyp_27124 : WittSubspaceStruct322 g := (T.c : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_670 g ^ (g + 2))
  let V : MatrixStruct28 g M → Fin g → WittSubspaceStruct322 g :=
    fun e j => algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_456 {j} M e.1)
  have hD : ∀ E : Fin g → (mvpolyPolyDef_358 T R U).E, T.ρ ((mvpolyPolyDef_358 T R U).D E) =
      h_step_hyp_27124 * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.prop_fld_230, matrixDetDef_70, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (WittSubspaceStruct322 g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (WittSubspaceStruct322 g) := Matrix.of fun i j => V (E i) j
    have artin_galois_le_lem_3434 : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (mvpolyPolyDef_358 T R U).D (Function.update E₀ j (E i))) =
        h_step_hyp_27124 • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, artin_galois_le_lem_3434, Matrix.smul_apply, of_apply, smul_eq_mul]
    have deriv_coeff_nat_deg_le_lem_6 : ∀ y : WittSubspaceStruct322 g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, matrix_det_card_eq_lem,
      Fintype.card_fin, hD, hD]
    change (h_step_hyp_27124 * A₀.det) ^ g * (h_step_hyp_27124 * B.det) = h_step_hyp_27124 * A₀.det * (h_step_hyp_27124 ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, deriv_coeff_nat_deg_le_lem_6 A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (mvpolyPolyDef_358 T R U).R a e e' c * X (.inl c)) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
        (∑ c, mvpolyPolyDef_410 R (T.val_fld_4770 a) e e' (T.val_fld_4770 c) * matrixSumMatrixDef_10 M (T.val_fld_4770 c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, witt_subspace_eq_of_mvpoly_poly_lem_52, T.prop_fld_1262]
    rw [hρ]
    convert map_zero (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))
    apply witt_subspace_eq_lem_1330
    intro p
    have hτ : Siegel (matrixDef_182 p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M)
        (matrixDef_668 M (matrixDef_182 p.1))) (R (T.val_fld_4770 a) e e' c') * matrixDef_668 M (matrixDef_182 p.1) c' = 0 :=
      ((hR (T.val_fld_4770 a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.val_fld_4770 (fun c' => MatrixLinearNs2920.value_2 p (mvpolyPolyDef_410 R (T.val_fld_4770 a) e e' c') *
      MatrixLinearNs2920.value_2 p (matrixSumMatrixDef_10 M c'))]
    simp only [witt_subspace_eq_lem_482]
    have hsum : ∑ c', MatrixLinearNs2920.value_2 p (mvpolyPolyDef_410 R (T.val_fld_4770 a) e e' c') *
        (p.1 none * matrixDef_668 M (matrixDef_182 p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (CoreArithmeticNs3768 g M) =>
          o.elim (matrixLinearDef_1310 M) (matrixDef_668 M (matrixDef_182 p.1))) (R (T.val_fld_4770 a) e e' c') *
            matrixDef_668 M (matrixDef_182 p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [witt_subspace_eq_lem_2464 hR p (T.val_fld_4770 a) e e' c']; ring
    rw [hsum, h, mul_zero]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
