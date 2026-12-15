module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace MatrixLinearNs2308

variable {R : Type} [CommRing R]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_624 (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyDef_66 R r G = rename ![CoreArithmeticNs2806.coreArithmeticDef_472, CoreArithmeticNs2806.mvpolyPolyDerivDef] G := by
  rw [mvpolyPolyDef_66, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem tot_deg_le_of_mvpoly_poly_lem_4 {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (mvpolyPolyDef_66 R r G).totalDegree ≤ q := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_624]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem sum_le_lem_832 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem sum_eq_lem_716 (r : ℕ) : (mvpolyPolyProdDef_48 R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvpoly_poly_tot_deg_le_lem_166 (r : ℕ) : (mvpolyPolyProdDef_18 R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvpoly_poly_tot_deg_le_lem_68 {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end MatrixLinearNs2308

open MatrixLinearNs2308 in
theorem abelianHeightsDef_650 : MatrixLinearNs2308 := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := tot_deg_le_of_mvpoly_poly_lem_4 r hG
  have hS := sum_le_lem_832 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_step_hyp_51420 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * mvpolyPolyDef_66 R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X CoreArithmeticNs2806.beta ^ r * X CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem : MvPolynomial (CoreArithmeticNs2806 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow CoreArithmeticNs2806.beta r).mul (isHomogeneous_X R CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * mvpolyPolyDef_66 R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (mvpolyPolyProdDef_48 R r * X CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((sum_eq_lem_716 r).mul (isHomogeneous_X R CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega))
  ·
    have hL : (X CoreArithmeticNs2806.lead : MvPolynomial (CoreArithmeticNs2806 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R CoreArithmeticNs2806.lead).totalDegree_le
    have hP : (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ K' * mvpolyPolyProdDef_18 R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow CoreArithmeticNs2806.coreArithmeticDef_472 K').mul (mvpoly_poly_tot_deg_le_lem_166 r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega)
    · exact (mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega)

end Arithmetic2.WittSubspaceNs82
