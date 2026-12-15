import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CoreArithmeticNs3106

theorem matrix_linear_exists_of_poly_lem {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have core_arithmetic_mem_lem_832 : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem convexMeasureDef_116 {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 → L) (z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : matrix_linear_mem_lem_1776 ^ 8 = 1) (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (h3 : matrix_linear_mem_lem_616 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L matrix_linear_mem_lem_1776 * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L matrix_linear_ne_zero_lem_38 * y 2) * (algebraMap k L matrix_linear_mem_lem_616 * y 3))
    (e2 : (algebraMap k L matrix_linear_ne_zero_lem_38 * y 2) ^ 2 + (algebraMap k L matrix_linear_mem_lem_616 * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L matrix_linear_mem_lem_1776 * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ IsAbelianHeightsEqPred604 δ β γ y := by
  refine ⟨α ^ 2 * matrix_linear_ne_zero_lem_38 ^ 4 * z0 ^ 4, α * matrix_linear_ne_zero_lem_38 * matrix_linear_mem_lem_616 * z0 ^ 6, -(α * z0 * matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38 ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * matrix_linear_ne_zero_lem_38 ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * matrix_linear_ne_zero_lem_38 ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * matrix_linear_ne_zero_lem_38 * matrix_linear_mem_lem_616 * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * matrix_linear_ne_zero_lem_38 ^ 8 * matrix_linear_mem_lem_616 ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38 ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * matrix_linear_mem_lem_1776 ^ 8 * (matrix_linear_ne_zero_lem_38 ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L matrix_linear_ne_zero_lem_38) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [IsAbelianHeightsEqPred604, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set polynomial_rings_lt_lem_158 := algebraMap k L z0
    set abelianHeightsDef_260 := algebraMap k L matrix_linear_mem_lem_1776
    set complexAnalyticDef_38 := algebraMap k L matrix_linear_ne_zero_lem_38
    set complexAnalyticDef_128 := algebraMap k L matrix_linear_mem_lem_616
    constructor
    · linear_combination (a ^ 2 * complexAnalyticDef_38 ^ 4 * polynomial_rings_lt_lem_158 ^ 4) * polynomial_rings_lt_lem_158 ^ 6 * e1
        + (-(a ^ 2 * complexAnalyticDef_38 ^ 4 * polynomial_rings_lt_lem_158 ^ 4 * y 0 ^ 2) - a ^ 2 * polynomial_rings_lt_lem_158 ^ 2 * abelianHeightsDef_260 ^ 2 * complexAnalyticDef_38 ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * polynomial_rings_lt_lem_158 ^ 2 * abelianHeightsDef_260 ^ 2 * complexAnalyticDef_38 ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * complexAnalyticDef_38 ^ 4 * polynomial_rings_lt_lem_158 ^ 4) * complexAnalyticDef_38 ^ 6) * e2
        + (a ^ 2 * complexAnalyticDef_38 ^ 2 * complexAnalyticDef_128 ^ 2 * polynomial_rings_lt_lem_158 ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * complexAnalyticDef_38 ^ 4 * polynomial_rings_lt_lem_158 ^ 4 * y 2 ^ 2 + a ^ 2 * complexAnalyticDef_38 ^ 2 * complexAnalyticDef_128 ^ 2 * polynomial_rings_lt_lem_158 ^ 4 * y 3 ^ 2) * H2

end CoreArithmeticNs3106

namespace CoreArithmeticNs3106

theorem matrix_linear_prop_of_matrix_lem {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (p1 p2 core_arithmetic_ne_zero_lem_70 : Fin 4)
    (n1 : p1 ≠ 0) (polynomial_rings_not_lem_24 : p2 ≠ 0) (convexMeasureDef_106 : core_arithmetic_ne_zero_lem_70 ≠ 0) (h_ne_zero_hyp_1738 : p1 ≠ p2) (h_ne_hyp_386 : p1 ≠ core_arithmetic_ne_zero_lem_70) (h_ne_hyp_416 : p2 ≠ core_arithmetic_ne_zero_lem_70)
    (z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : matrix_linear_mem_lem_1776 ^ 8 = 1) (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (h3 : matrix_linear_mem_lem_616 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L matrix_linear_mem_lem_1776 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L matrix_linear_ne_zero_lem_38 * a p2) * (algebraMap k L matrix_linear_mem_lem_616 * a core_arithmetic_ne_zero_lem_70))
    (e2 : (algebraMap k L matrix_linear_ne_zero_lem_38 * a p2) ^ 2 + (algebraMap k L matrix_linear_mem_lem_616 * a core_arithmetic_ne_zero_lem_70) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L matrix_linear_mem_lem_1776 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      IsAbelianHeightsEqPred604 δ β γ (a ∘ derivDef_2 j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have matrix_linear_eq_lem_12938 : core_arithmetic_ne_zero_lem_70 = 1 ∨ core_arithmetic_ne_zero_lem_70 = 2 ∨ core_arithmetic_ne_zero_lem_70 = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases matrix_linear_eq_lem_12938 with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 polynomial_rings_not_lem_24 convexMeasureDef_106 h_ne_zero_hyp_1738 h_ne_hyp_386 h_ne_hyp_416; decide)
    | (refine ⟨0, convexMeasureDef_116 _ z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [derivDef_2, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, convexMeasureDef_116 _ z0 matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 matrix_linear_ne_zero_lem_38 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [derivDef_2, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, convexMeasureDef_116 _ z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [derivDef_2, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, convexMeasureDef_116 _ z0 matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 matrix_linear_ne_zero_lem_38 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [derivDef_2, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, convexMeasureDef_116 _ z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [derivDef_2, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, convexMeasureDef_116 _ z0 matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 matrix_linear_ne_zero_lem_38 α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [derivDef_2, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 core_arithmetic_ne_zero_lem_70 : Fin 4) (h_ne_hyp_146 : p0 ≠ p1) (h_ne_hyp_226 : p0 ≠ p2) (h_ne_hyp_248 : p0 ≠ core_arithmetic_ne_zero_lem_70) (h_ne_zero_hyp_1738 : p1 ≠ p2)
    (h_ne_hyp_386 : p1 ≠ core_arithmetic_ne_zero_lem_70) (h_ne_hyp_416 : p2 ≠ core_arithmetic_ne_zero_lem_70) (z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : matrix_linear_mem_lem_1776 ^ 8 = 1) (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (h3 : matrix_linear_mem_lem_616 ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L matrix_linear_mem_lem_1776 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L matrix_linear_ne_zero_lem_38 * a p2) * (algebraMap k L matrix_linear_mem_lem_616 * a core_arithmetic_ne_zero_lem_70))
    (e2 : (algebraMap k L matrix_linear_ne_zero_lem_38 * a p2) ^ 2 + (algebraMap k L matrix_linear_mem_lem_616 * a core_arithmetic_ne_zero_lem_70) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L matrix_linear_mem_lem_1776 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      IsAbelianHeightsEqPred604 δ β γ (a ∘ derivDef_2 j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ core_arithmetic_ne_zero_lem_70 = 0 := by omega
  have matrixLinearDef_936 : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * matrix_linear_mem_lem_1776) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * matrix_linear_ne_zero_lem_38) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have coreArithmeticDef_2204 : (ω * matrix_linear_mem_lem_616) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact matrix_linear_prop_of_matrix_lem a p1 p2 core_arithmetic_ne_zero_lem_70 h_ne_hyp_146.symm h_ne_hyp_226.symm h_ne_hyp_248.symm h_ne_zero_hyp_1738 h_ne_hyp_386 h_ne_hyp_416 z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α hα h0 h1 h2 h3
      e1 e2
  · exact matrix_linear_prop_of_matrix_lem a p0 p2 core_arithmetic_ne_zero_lem_70 h_ne_hyp_146 h_ne_zero_hyp_1738.symm h_ne_hyp_386.symm h_ne_hyp_226 h_ne_hyp_248 h_ne_hyp_416 matrix_linear_mem_lem_1776 z0 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact matrix_linear_prop_of_matrix_lem a core_arithmetic_ne_zero_lem_70 p0 p1 h_ne_hyp_416.symm h_ne_hyp_226 h_ne_zero_hyp_1738 h_ne_hyp_248.symm h_ne_hyp_386.symm h_ne_hyp_146 (ω * matrix_linear_ne_zero_lem_38) (ω * matrix_linear_mem_lem_616) (ω * z0)
      (ω * matrix_linear_mem_lem_1776) α hα g2 coreArithmeticDef_2204 matrixLinearDef_936 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact matrix_linear_prop_of_matrix_lem a p2 p0 p1 h_ne_hyp_416 h_ne_hyp_248 h_ne_hyp_386 h_ne_hyp_226.symm h_ne_zero_hyp_1738.symm h_ne_hyp_146 (ω * matrix_linear_mem_lem_616) (ω * matrix_linear_ne_zero_lem_38) (ω * z0)
      (ω * matrix_linear_mem_lem_1776) α hα coreArithmeticDef_2204 g2 matrixLinearDef_936 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end CoreArithmeticNs3106

theorem CoreArithmeticNs3106 : PolynomialRingsNs74 := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := CoreArithmeticNs3106.matrix_linear_exists_of_poly_lem ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := CoreArithmeticNs3106.matrix_linear_exists_of_poly_lem ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨matrix_linear_mem_lem_1776, h1, rfl⟩ := CoreArithmeticNs3106.matrix_linear_exists_of_poly_lem ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨matrix_linear_ne_zero_lem_38, h2, rfl⟩ := CoreArithmeticNs3106.matrix_linear_exists_of_poly_lem ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨matrix_linear_mem_lem_616, h3, rfl⟩ := CoreArithmeticNs3106.matrix_linear_exists_of_poly_lem ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply CoreArithmeticNs3106.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end Arithmetic2.PlaneOctic
