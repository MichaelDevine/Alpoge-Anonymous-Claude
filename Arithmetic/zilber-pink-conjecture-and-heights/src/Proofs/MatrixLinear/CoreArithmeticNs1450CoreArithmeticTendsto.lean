import Proofs.ArtinGalois.CoreArithmeticNs1450CoreArithmeticNs3170
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.ComplexAnalytic.LComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1450
open Matrix PureShimura.L

theorem core_arithmetic_prop_of_tendsto_lem_2 (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (mkPlacedTensor : IsMatrixLinearEqPred1402) (S : WittSubspaceNs1120) : IsArtinGaloisEqPred1820 S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 (S.C D)) σ y y u m).1
  have o := abelian_heights_eq_lem_404 a
  obtain ⟨V, l, t, e⟩ := (val_fld_3346 D U y).1 o
  have q : matrixLinearDef_666 V ⊓ D.pp y = matrixLinearDef_666 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 l)) (by
    rw [finrank_eq_lem_152 o, finrank_eq_lem_152 t.1]; exact Nat.mul_le_mul_left 2 ((val_fld_3436 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : MatrixLinearNs1520 D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_of_submodule_lem V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (complex_analytic_eq_zero_lem_56 t.1 _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)) z
    have c := sub_mem k (l mvpoly_poly_eq_lem_1986)
    exact Submodule.mem_sup.2 ⟨b, mvpoly_poly_eq_lem_1986, z - b, ⟨c, (h _).2 (complex_analytic_eq_zero_lem_56 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [matrix_eq_lem_1636, complex_analytic_eq_zero_lem_58 polynomial_rings_eq_lem_4406 _ (matrix_linear_mem_of_submodule_lem_232 t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (CombinatoricsGraphNs26 u) s s).mpr ((MatrixLinearNs806.k D u u' w _ _ (core_arithmetic_eq_lem_19620 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => mkPlacedTensor D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end PureShimura.CoreArithmeticNs1450
