import Proofs.MatrixLinear.MatrixLinearNs416CardLeMvpoly
import Proofs.CoreArithmetic.MatrixLinearNs826PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs416
open PureShimura PureShimuraBounds.K
theorem abs_iff_lem_174 (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem matrix_linear_eq_lem_3946 {b : ℕ} (h : ContainsSpecialLinear b) : ∃ ζ, PolynomialRingsNs410 (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ SchemesCurvesNs450 b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := CoreArithmeticNs186.polynomialRingsDef_528 b {z | PolynomialRingsNs410 b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => abs_iff_lem_174 σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => abs_iff_lem_174 σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem matrix_linear_eq_of_ideal_lem (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : MatrixLinearNs826.IsBijIffPred) (it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (c2 : PureShimura.F.ArtinGaloisNs674) (un : MatrixLinearNs826.MatrixStruct100) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70)
    (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_3346 : PureShimura.F.PolynomialRingsNs1912) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (el : MatrixLinearNs826.IsAbsExistsPred82) (fx : MatrixLinearNs826.ArtinGaloisStruct484)
    (absDef_436 : MatrixLinearNs826.IsFinrankInjEqZeroPred) (mvpoly_poly_le_of_submodule_lem : MatrixLinearNs826.IsPolynomialRingsExistsPred372) (poly_prop_of_coeff_lem_4 : MatrixLinearNs826.IsMatrixLinearExistsPred546) (convexMeasureDef_662 : MatrixLinearNs826.IsSchemesCurvesExistsPred116) (hk : MatrixLinearNs826.IsPolynomialRingsIffPred40) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsAbelianHeightsEqPred958 F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨N₀, n0, n1, mk⟩ := core_arithmetic_eq_lem_6862 core_arithmetic_le_lem_6338 IsMvpolyPolyCardExistsPred10 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el fx absDef_436 val_fld_3346 abs_subset_lem (matrix_linear_eq_lem_12628 q.sd (abs_eq_lem_1510 g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 using fun M => matrix_linear_eq_lem_3946 (b := F (max R (N₀ * M))) (q.sd.1.trans ((abs_eq_lem_1510 g R).trans (fr M)))
  obtain ⟨C, c1, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := MatrixLinearNs826.MatrixLinearNs2068.CoreArithmeticNs3508.card_lt_lem_64 (K := K) (Y := Y) cn artinGaloisDef_132 det_deriv_eq_lem_6 it polynomialRingsDef_692 c2 un primeDef_258 core_arithmetic_le_lem_6338 IsMvpolyPolyCardExistsPred10 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el mvpoly_poly_le_of_submodule_lem poly_prop_of_coeff_lem_4 convexMeasureDef_662 hk he n0 mk ζ
    fun M a b => ⟨matrix_linear_ne_zero_lem_38 M, fun σ s => have f := (matrix_linear_mem_lem_616 M σ).1 s
      ⟨(matrix_linear_mem_lem_616 3 σ).2 fun z m => f z (matrix_linear_le_lem_554 m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (matrix_linear_le_lem_554 (P.coeff_ne_zero_lem_18 Complex.ofRealHom (matrix_linear_eq_lem_8650 q.sd Complex.ofRealHom (MatrixLinearNs826.MatrixLinearNs2740.combinatoricsGraphDef_12 matrix_linear_eq_lem_10350 he) i j))
          (((core_arithmetic_le_lem_4240 (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, matrix_linear_eq_lem_12938, fun B l M m => ⟨combinatoricsGraphDef_634 ▸ matrix_linear_le_lem_554 (matrix_linear_mem_lem_1776 M) ?_, combinatoricsGraphDef_290 M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (core_arithmetic_le_lem_4240 (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((core_arithmetic_le_lem_4240 (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (abs_eq_lem_1510 g _).trans (abs_eq_lem_1510 g _)
  have polynomial_rings_le_lem_1128 : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((abs_sum_eq_lem_10 _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (abs_eq_lem_1510 g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans polynomial_rings_le_lem_1128)))).trans
    (polynomial_rings_le_lem_860 g (j := 5) (k := 99) (by omega) B))

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs416
