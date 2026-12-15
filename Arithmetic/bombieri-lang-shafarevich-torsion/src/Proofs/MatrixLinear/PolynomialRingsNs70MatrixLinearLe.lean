module
public import Proofs.AbelianHeights.PolynomialRingsNs70MatrixLinearNs1008
public import Proofs.CombinatoricsGraph.EffectiveFormQuotientsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs70
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs1008

theorem matrix_linear_le_lem_1734 {a : ℕ} {G G' : ℕ → ℕ} (hS : Arithmetic2.V.WittSubspaceNs66.CoreArithmeticNs24 a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have h_le_hyp_5482 : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold Arithmetic2.V.WittSubspaceNs66.coreArithmeticDef_1626
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have coreArithmeticDef_2274 : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le h_le_hyp_5482 n
  have val_fld_5206 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (coreArithmeticDef_2274 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have matrix_eq_lem_2288 : (g + 2) ^ 4 ≤ Arithmetic2.V.WittSubspaceNs66.coreArithmeticDef_1626 a g := by
    unfold Arithmetic2.V.WittSubspaceNs66.coreArithmeticDef_1626
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (matrix_eq_lem_2288.trans ((hS.1.2 g).trans (val_fld_5206.trans (hS.2 g))))

end MatrixLinearNs1008

open MatrixLinearNs1008 CombinatoricsGraphQuotientsNs in
theorem det_ne_zero_lem_112 : MatrixLinearNs1008 := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (matrixDetDerivDef ρ).det ≠ 0 := by rw [matrix_det_eq_of_mvpoly_poly_lem_34]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := matrix_linear_le_lem_1734 hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have h_eq_hyp_6446 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_6446 (card_prop_of_mvpoly_poly_lem_16 hρ s l),
    witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_6446 (det_card_prop_of_mvpoly_poly_lem_6 hρ), hD, det_eq_of_mvpoly_poly_lem_8 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((det_eq_of_mvpoly_poly_lem_8 hT' s l).trans (det_eq_of_mvpoly_poly_lem_8 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, mvpoly_poly_le_lem_90 _, mvpoly_poly_eq_lem_34 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDetDef_4]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (det_card_prop_of_mvpoly_poly_lem_8 _ fun s t => card_prop_of_mvpoly_poly_lem_16 hρ s (I t)),
    witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun t _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (det_card_prop_of_mvpoly_poly_lem_6 hρ) (mvpoly_poly_inj_le_lem_8 (I t))),
    ?_, matrix_det_eq_of_mvpoly_poly_lem_26 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs70
