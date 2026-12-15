import Proofs.ComplexAnalytic.ComplexAnalyticNs14Pull
import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.MatrixLinear.ComplexAnalyticNs6MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs856
open Matrix PureShimura.ComplexAnalyticNs6 PureShimura.L

theorem core_arithmetic_eq_lem_2450 (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (norm_exists_lem_134 : IsDiffExistsPred10) (matrix_exists_lem_48 : IsMvpolyPolySumExistsPred16) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) : IsMvpolyPolyExistsPred290 := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := PureShimura.MatrixLinearNs1216.ComplexAnalyticNs14.complex_analytic_mem_of_cont_lem norm_exists_lem_134 matrix_linear_eq_lem_1488 P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine CoreArithmeticNs2580.matrix_linear_exists_of_sum_lem val_fld_3346 D (fun γ : IsMultiplicativeSpectrumPoint g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.schemes_curves_eq_lem_248 γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_exists_lem_48 _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, mvpoly_poly_eq_lem_1986 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (polynomial_rings_eq_lem_4406 b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← matrix_linear_eq_lem_7996, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end PureShimura.H.PolynomialRingsNs856
