import Proofs.PolynomialRings.PolynomialRingsNs1032SumProdEq
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs1170.C
open UniformBounds UniformBounds.MatrixLinearNs176.CoreArithmeticNs24 MatrixLinearNs2160.MatrixLinearNs718.J
theorem core_arithmetic_prop_lem_2272 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : ConvexMeasureNs1340 φ a b) (h' : ConvexMeasureNs1340 φ a' b') (n : b' ≠ 0) : ConvexMeasureNs1340 φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (core_arithmetic_exists_lem_50 : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ core_arithmetic_exists_lem_50, pow_succ, Finset.prod_mul_distrib]
  ring
variable (val_exists_lem_172 : IsCardValIffPred) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : ArtinGaloisNs1316 u E) {U : ValuationSubring L} (d : MatrixLinearRingNs4 k U) {Θ a b m : L} (h_ne_zero_hyp_1596 : Θ ≠ 0) (matrix_linear_eq_lem_8260 : ∀ g, ArtinGaloisNs1958 E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ ArtinGaloisNs1958 E U 1 (b * Θ) (U.valuation β ^ r) →
    ArtinGaloisNs1958 E U 1 m (U.valuation β))
include val_exists_lem_172 f d h_ne_zero_hyp_1596 matrix_linear_eq_lem_8260
theorem matrix_linear_eq_lem_4104 {β : L} (h_ne_zero_hyp_1158 : β ≠ 0) (h : ArtinGaloisNs1958 E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 h_ne_zero_hyp_1158
  have := matrix_linear_eq_lem_8260 _ (((val_exists_lem_172 k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 h_ne_zero_hyp_1596)]
include H
theorem mvpoly_poly_eq_lem_1986 {γ : U.ValueGroup} (h_det_ne_zero_hyp_26 : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_ne_zero_hyp_1158 := (Valuation.ne_zero_iff _).1 h_det_ne_zero_hyp_26
  exact matrix_linear_eq_lem_4104 val_exists_lem_172 f d h_ne_zero_hyp_1596 matrix_linear_eq_lem_8260 h_ne_zero_hyp_1158 (H β h_ne_zero_hyp_1158 (.inl h))
theorem polynomial_rings_eq_lem_4406 (val_iff_lem_404 : IsMatrixLinearExistsPred654) (n0 : 0 < n) {γ : U.ValueGroup} (h_det_ne_zero_hyp_26 : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_ne_zero_hyp_1158 := (Valuation.ne_zero_iff _).1 h_det_ne_zero_hyp_26
  obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := val_exists_lem_172 k L f.fg σ u E f U d
  by_cases c : ArtinGaloisNs1958 E U 1 Θ 1
  · exact matrix_linear_eq_lem_4104 val_exists_lem_172 f d h_ne_zero_hyp_1596 matrix_linear_eq_lem_8260 h_ne_zero_hyp_1158 (H β h_ne_zero_hyp_1158 (.inr ⟨h, (linear_recurrence_eq_lem_500 _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, val_iff_lem_160, un⟩ := (val_iff_lem_404 k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 h_ne_zero_hyp_1596
  have t := H (β / z i) (div_ne_zero h_ne_zero_hyp_1158 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 h_det_ne_zero_hyp_26) un.2.1) zero_le n0.ne')))
  rw [linear_recurrence_eq_lem_486 z i _ _ _ val_iff_lem_160 un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (IsDerivExistsPred14 E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end UniformPoints2.CoreArithmeticNs1170.C
