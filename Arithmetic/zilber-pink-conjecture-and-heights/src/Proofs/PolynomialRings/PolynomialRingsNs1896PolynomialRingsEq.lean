import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.KCoreArithmeticNs2824

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.PolynomialRingsNs1896
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 MvPolynomial PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open PureShimuraBounds.K in
theorem polynomial_rings_eq_lem_6440 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) : PureShimuraBounds.M.IsMatrixLinearEqPred950 ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h.2.2.2.2.2).comp
  have c : PureShimuraBounds.diff_deriv_eq_lem ℂ (m.κ → ℂ) ≤ R := by simpa [PureShimuraBounds.diff_deriv_eq_lem, PureShimuraBounds.MatrixLinearNs44.ι] using h.2.1
  have u : ∀ j, PureShimuraBounds.diff_deriv_eq_lem ℂ Unit ≤ j := fun j => by simp [PureShimuraBounds.diff_deriv_eq_lem, PureShimuraBounds.MatrixLinearNs44.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit _ _ (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 5) b) (u _) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred c)
    (fun _ q => q.2 ∈ Set.range (PureShimuraBounds.M.polynomial_rings_eq_lem_4492 m) ∧ q.2 k ≠ 0) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at r
  have xs := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit _ _ (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (u _) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred c) () _ (·.elim) r
  rw [PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at xs
  replace xs : PureShimuraBounds.M.CombinatoricsGraphNs270 m (ℱ R) y := PureShimuraBounds.M.matrix_le_lem_198 xs diffOnDiffProdDef.polynomial_rings_le_lem_1280
  exact ⟨y, xs.IsConvexMeasureExistsPred2 p hp lt V v, PureShimuraBounds.M.val_le_lem_124 (xs.polynomial_rings_exists_lem_10 k) n p hp lt V v⟩
end PureShimura.PolynomialRingsNs526.PolynomialRingsNs1896
