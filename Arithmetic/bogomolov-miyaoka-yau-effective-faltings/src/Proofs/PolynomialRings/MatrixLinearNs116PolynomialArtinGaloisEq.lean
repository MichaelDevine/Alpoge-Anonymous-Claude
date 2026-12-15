import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRings960

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {n : ℕ}

def artin_galois_eq_lem_56 (Δ : MvPolynomial (Fin n) ℂ) (ξ : Space2 n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + matrixNormSumDef ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : Space2 n)

theorem mvpoly_poly_iff_lem_110 : 0 ≤ artin_galois_eq_lem_56 Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (cont_lt_lem_10 ξ) _).le

theorem mvpoly_poly_norm_iff_lem : 0 < artin_galois_eq_lem_56 Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [artin_galois_eq_lem_56, div_pos_iff_of_pos_right (pow_pos (cont_lt_lem_10 ξ) _), norm_pos_iff]

theorem mvpoly_poly_tot_deg_le_lem_94 : artin_galois_eq_lem_56 Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (norm_le_lem_202 ξ))

theorem mvpoly_poly_tot_deg_iff_lem_4 : ‖MvPolynomial.eval ξ Δ‖ = artin_galois_eq_lem_56 Δ ξ * (1 + matrixNormSumDef ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (cont_lt_lem_10 ξ) _).ne').symm

theorem mvpoly_poly_tot_deg_iff_lem_22 (a : ℕ) (t C : ℝ) : artin_galois_eq_lem_56 Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + matrixNormSumDef ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [artin_galois_eq_lem_56, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (cont_lt_lem_10 ξ) _)]

theorem polynomial_rings_exists_lem_166 : ∃ K ≥ (1 : ℝ), ∀ ξ, artin_galois_eq_lem_56 Δ ξ * (1 + matrixNormSumDef ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := exp_norm_le_of_mvpoly_poly_lem Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [mvpoly_poly_tot_deg_iff_lem_4, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (cont_lt_lem_10 ξ) _)

theorem polynomial_rings_exists_lem_644 : ∃ K ≥ (1 : ℝ), ∀ ξ, artin_galois_eq_lem_56 Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := polynomial_rings_exists_lem_166 Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (mvpoly_poly_iff_lem_110 Δ ξ) (norm_le_lem_202 ξ)).trans (h ξ)⟩

theorem polynomial_rings_exists_lem_504 {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, artin_galois_eq_lem_56 Δ ξ ^ b ≤ K * artin_galois_eq_lem_56 Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := polynomial_rings_exists_lem_644 Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mvpoly_poly_iff_lem_110 Δ ξ) (h ξ) c) (pow_nonneg (mvpoly_poly_iff_lem_110 Δ ξ) a)

end Polynomial

variable {X : Type} {U : MatrixLinearNs626 X n}

theorem mvpoly_poly_log_eq_lem_2 {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (artin_galois_eq_lem_56 U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [artin_galois_eq_lem_56, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (cont_lt_lem_10 _) _).ne', Real.log_pow, MatrixLinearNs626.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem polynomial_rings_prop_of_norm_lem_6 {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.MatrixLinearNs1264 f :=
  ⟨hf, a, C, fun x hx => (mvpoly_poly_tot_deg_iff_lem_22 _ _ _ _ _).1 (h x hx)⟩

theorem norm_exists_lem_44 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.MatrixLinearNs1264 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := mvpoly_poly_tot_deg_exists_lem_26 h
  exact ⟨a, C, hC, fun i x hx => (mvpoly_poly_tot_deg_iff_lem_22 _ _ _ _ _).2 (hb i x hx)⟩

theorem polynomial_rings_exists_lem_600 (fl : IsMvpolyPolyTotDegExistsPred22) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.MatrixLinearNs1264 (W i)) (h : ∀ x ∈ U.Ω, 0 < cont_measurable_norm_eq_lem W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a ≤ C * cont_measurable_norm_eq_lem W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * 1 ≤ C * cont_measurable_norm_eq_lem W x := by
    rw [mvpoly_poly_tot_deg_iff_lem_22, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end Arithmetic2.MilnorWood.MatrixLinearNs116
