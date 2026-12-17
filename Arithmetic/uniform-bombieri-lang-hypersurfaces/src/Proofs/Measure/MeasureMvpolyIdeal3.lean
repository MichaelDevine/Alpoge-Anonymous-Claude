import Proofs.Measure.MeasureMvpolyPoly12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs4272

private def mvpolyIdealComplexDef_51 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := aux_le_lem_6205 U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := aux_le_lem_6205 U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (aux_le_lem_6781 U.Δ (U.p x)) (a + a')
    calc _ ≤ aux_sym_177 U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * aux_sym_177 U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := norm_eval_le_of_complex_lem P
    obtain ⟨K, hK, k⟩ := aux_le_lem_1830 U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := aux_le_lem_6781 U.Δ (U.p x)
    have h₁ := (lt_of_complex_lem_25 (U.p x)).le
    calc _ = aux_sym_177 U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ aux_sym_177 U.Δ (U.p x) ^ P.totalDegree * (B * (1 + aux_sym_1914 (U.p x)) ^ P.totalDegree) *
          (aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (aux_sym_177 U.Δ (U.p x) * (1 + aux_sym_1914 (U.p x))) ^ P.totalDegree *
          (aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem le_of_mvpoly_complex_lem_3 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (mvpolyIdealComplexDef_51 U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra aux_sym_8036
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ aux_sym_8036
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := aux_le_lem_6781 U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact mvpoly_norm_le_lem_4 _ _

end AuxNs4272

end aux_sym_5167.aux_sym_7962.AuxNs362
