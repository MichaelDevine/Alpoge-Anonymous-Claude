import Proofs.MatrixLinear.WittSubspaceNs178SubmoduleExists18
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
open PureShimura Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Function
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_mem_lem_578)
open ArtinGaloisNs2270 (IsIdealAbsExistsPred IsAbelianHeightsLePred24 tensorPower core_arithmetic_le_lem_90 linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem core_arithmetic_exists_lem_52 {σ τ : Type} {α : Matrix σ τ ℚ} (h : MatrixLinearNs1734 R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.CoreArithmeticNs186.norm_le_lem_130 R (α i j) (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem core_arithmetic_eq_lem_6146 {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ContainsSpecialLinear R) (c : Fintype.card ι ≤ R) (h : ∀ i, PolynomialRingsNs410 R (f i)) :
    PolynomialRingsNs410 (A 1 R) (∑ i, f i) := matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_prod_le_lem_10 c fun i _ => h i) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 b)
theorem prod_prop_of_card_lem {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ContainsSpecialLinear R) (c : Fintype.card ι ≤ R) (h : ∀ i, PolynomialRingsNs410 R (f i)) :
    PolynomialRingsNs410 (A 1 R) (∏ i, f i) := matrix_linear_le_lem_554 (PolynomialRingsNs274.prod_le_of_card_lem_2 c fun i _ => h i) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 b)
theorem matrix_linear_eq_lem_1092 (b : ContainsSpecialLinear R) (n : D.n ≤ R) (h : MatrixLinearNs1734 R α) (s : IsArtinGaloisEqPred1018 ℝ R y) : IsArtinGaloisEqPred1018 ℝ (A 2 R) (submoduleMatrixMatrixDef_2 α *ᵥ y) := fun j =>
  core_arithmetic_eq_lem_6146 (R := A 1 R) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (IsIdealAbsExistsPred ((Fintype.card_fin _).trans_le n)) fun i => matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_le_lem_134
    (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 b)
theorem core_arithmetic_le_lem_6682 (g : PolynomialRingsNs712 F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ IsCombinatoricsGraphLePred60 F B :=
  (h.trans (core_arithmetic_le_lem_4240 l _)).trans ((g.le _).trans (polynomial_rings_le_lem_860 g (j := 4) (k := 99) (by omega) B))
theorem toF (g : PolynomialRingsNs712 F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (core_arithmetic_le_lem_4240 l _)).trans (g.le _)
theorem core_arithmetic_ne_zero_lem_516 (mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.MatrixLinearNs1270) {κ : Type} [Fintype κ] {u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : AbelianHeightsNs490 D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := mvpolyPolyIdealDef_138 D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
