import Proofs.MatrixLinear.UMatrixLinearEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.UMatrixLinearExistsPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix PureShimura.L
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs)
open N.A (CoreArithmeticNs2378 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48)
open scoped N.CoreArithmeticNs3758
theorem submodule_eq_zero_lem_34 (w : MatrixLinearNs1074) (z : MatrixLinearNs180) : IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ (B : ℕ) (α : Fin 2 → CoreArithmeticNs1920 D.n ℚ) x, 0 < B → (∀ i, D.MatrixLinearNs62 D (α i) ∧ IsMatrixMatrixExistsPred24 B (α i) ∧
    coreArithmeticDef_224 (α i) x = x) → MatrixLinearReductionNs D B x → ∃ v a : Fin D.n → IsPolynomialRingsEqPred490 D.n ℤ, (∀ j, (∀ i, artin_galois_iff_lem_86 (α i) *ᵥ card_iff_lem_18 (v j) = card_iff_lem_18 (v j) ∧
      artin_galois_iff_lem_86 (α i) *ᵥ card_iff_lem_18 (a j) = card_iff_lem_18 (a j)) ∧ euclid_norm_eq_lem_8 D x (card_iff_lem_18 (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, artin_galois_iff_lem_86 (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ card_iff_lem_18 (a j) = 0) ∧ ((∀ j, ad D.L ℝ (card_iff_lem_18 (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => card_iff_lem_18 (a j))) := fun n => by
  obtain ⟨c, w⟩ := combinatorics_graph_exists_lem_282 w n
  obtain ⟨c1, matrix_linear_mem_lem_1776⟩ := matrix_linear_exists_lem_438 z n 4
  obtain ⟨c2, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_lem_438 z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x constantZero h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZero
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := matrix_linear_le_lem_368 S.1
  choose q q0 witt_subspace_eq_lem_336 deriv_norm_integral_le_lem_2 using fun i => (h i).2.1
  let A : Fin 2 → IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := fun i => (q i : ℝ) • ((artin_galois_iff_lem_86 (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ artin_galois_iff_lem_86 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (artin_galois_iff_lem_86 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (combinatoricsGraphDef_40 P j) ∈ abelianHeightsDef_72 D.n ∧ CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) (A i (combinatoricsGraphDef_40 P j)) (A i (combinatoricsGraphDef_40 P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (artin_galois_iff_lem_86 (α i) *ᵥ combinatoricsGraphDef_40 P j - combinatoricsGraphDef_40 P j) ∈ _ ∧ CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D x) ((q i : ℝ) • (artin_galois_iff_lem_86 (α i) *ᵥ combinatoricsGraphDef_40 P j - combinatoricsGraphDef_40 P j)) ((q i : ℝ) • _) ≤ _
    have := matrix_linear_exists_lem_320 (det_mem_lem_34 (h i).1).1 x (combinatoricsGraphDef_40 P j) (combinatoricsGraphDef_40 P j)
    have a := core_arithmetic_eq_lem_14088 t (S.mvpoly_poly_eq_lem j) (S.mvpoly_poly_eq_lem j)
    rw [show artin_galois_iff_lem_86 (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (combinatoricsGraphDef_40 P j) ▸ sub_mem (matrix_linear_mem_lem_1806 (deriv_norm_integral_le_lem_2 i) (matrix_linear_exists_lem_610 j)) (matrix_linear_mem_lem_1932 ⟨q i, rfl⟩ (matrix_linear_exists_lem_610 j)), (matrix_linear_le_lem_2160 _ _).trans_le
      ((artin_galois_le_lem_212 t (combinatorics_graph_le_lem_3122 t (q i).cast_nonneg ((Nat.cast_le.2 (witt_subspace_eq_lem_336 i)).trans tb)) ((C.tensor_liouville_eq_lem_36 _ _).trans
        (by linarith [core_arithmetic_eq_lem_14088 t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := matrix_linear_mem_lem_1776 D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := matrix_linear_ne_zero_lem_38 D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (computable_le_lem_16 t (by omega))⟩, fun j i => ⟨matrix_linear_exists_lem_448 (v1 j).1 (matrix_linear_exists_lem_610 i),
      (C.mvpoly_poly_lin_indep_le_lem _ _).trans ((artin_galois_le_lem_212 t (v1 j).2.1 (S.mvpoly_poly_eq_lem i) (C.complex_analytic_le_lem_20 _)).trans (computable_le_lem_16 t (by omega)))⟩⟩)
  choose v' core_arithmetic_eq_lem_15176 using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => card_iff_lem_18 (v' j)) = v := funext core_arithmetic_eq_lem_15176
  obtain rfl : (fun j => card_iff_lem_18 (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (matrix_linear_eq_zero_lem_976 _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [matrix_eq_lem_1910, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (card_iff_lem_18 (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end PureShimura.CoreArithmeticNs3740.U
