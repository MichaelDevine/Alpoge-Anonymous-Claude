import Proofs.ArtinGalois.MatrixLinearNs1520ArtinGaloisLe
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1520
open Matrix NumberField MatrixLinearNs2200
open L (MatrixLinearNs2814)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
theorem artin_galois_eq_lem_170 [PureShimuraBounds.T.Sc] (ncard_eq_lem_8 : PureShimura.CoreArithmeticNs2568.T.IsFinrankCardNcardLePred) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : PureShimura.CoreArithmeticNs2568.T.MatrixLinearNs1958 := by
  intro c c₁
  obtain ⟨K, ncard_eq_lem_8⟩ := ncard_eq_lem_8 (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := deriv_eq_lem_6 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1
  have z := complexAnalyticDef_58 s core_arithmetic_eq_lem_20068
  have g : ∀ d ∈ Q κ.D₁, MatrixLinearNs2814 κ.D₁.L (polynomial_rings_eq_of_matrix_lem_166 d.1) ∧ κ.b.J * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 d.1 = polynomial_rings_eq_of_matrix_lem_166 d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (MatrixLinearNs1282.submodule_iff_lem_66.1 (MatrixLinearNs1282.matrix_linear_mem_lem_1398 (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : MatrixLinearNs1452 κ.D₁.n, polynomial_rings_eq_of_matrix_lem_166 (d * d').1 = polynomial_rings_eq_of_matrix_lem_166 d.1 * polynomial_rings_eq_of_matrix_lem_166 d'.1 := fun d d' => complex_analytic_eq_of_matrix_lem_20 (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : MatrixLinearNs1452 κ.D₁.n, polynomial_rings_eq_of_matrix_lem_166 d.1 * polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact matrix_sum_mem_lem_10 (Rat.castHom ℂ)
  refine (card_le_of_mvpoly_poly_lem_20 (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (ncard_eq_lem_8 _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.IsMvpolyPolyCoeffNeZeroPred.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [PolynomialRingsStruct202 s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases polynomial_rings_lt_lem_158 : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [polynomial_rings_lt_lem_158, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => polynomial_rings_lt_lem_158 (by rw [w, mulVec_zero])
    rw [w] at a a' polynomial_rings_lt_lem_158 ⊢
    have n0 : ∀ (d : MatrixLinearNs1452 κ.D₁.n) (x : ℂ), polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      polynomial_rings_lt_lem_158 (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • polynomial_rings_eq_of_matrix_lem_166 d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr k
    obtain ⟨l, hl⟩ := submodule_matrix_mem_lem_16 s.R' (s.R'.matrix_linear_eq_lem_8260 k) (val_lt_lem_128 ∘ s.R'.z k)
    rw [← show (s.R'.π k).map val_lt_lem_128 = _ from r.2.2.2.2.1, ← matrix_eq_lem_2548, (s.R'.matrix_linear_iff_of_submodule_lem_24 k).2.1] at hl
    refine ⟨_, norm_le_of_matrix_abs_lem_2 (matrix_linear_le_lem_32 s) (H := A * B) ((MatrixLinearNs1282.complexAnalyticDef_6 (Int.castRingHom ℚ) A B).trans (show PolynomialRingsNs1684.matrixMatrixDef_106 A * PolynomialRingsNs1684.matrixMatrixDef_106 B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 polynomial_rings_lt_lem_158
      (core_arithmetic_eq_lem_90 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun convexMeasureDef_642 => (s.R'.matrix_linear_iff_of_submodule_lem_24 k).1 (MatrixLinearNs1282.artin_galois_mem_lem_416 val_lt_lem_128 (by rw [← hl, convexMeasureDef_642, zero_smul, MatrixLinearNs1282.artin_galois_eq_zero_lem]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [matrix_eq_lem_2548, matrix_lt_lem_150 val_lt_lem_128 κ.b.rat.1 fun z m => (s.fl.1.2 z m val_lt_lem_128).2, ← hl, ← polynomial_rings_eq_of_mvpoly_poly_lem_1282 p, ← polynomial_rings_eq_of_mvpoly_poly_lem_1282 p, mulVec_smul, mulVec_smul, submoduleDef_176,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, polynomial_rings_eq_of_mvpoly_poly_lem_1282 p, (g _ (inv_mem m)).1.matrix_linear_le_of_matrix_lem_2]
    exact matrix_linear_eq_lem_13332 s.R' s.det_le_lem_16.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact abelian_heights_le_lem_14 ((card s.R').trans (κ.b.complexAnalyticDef_134.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1520
