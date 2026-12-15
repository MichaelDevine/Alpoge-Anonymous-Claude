import Proofs.LinearRecurrence.LinearRecurrenceNs130MvpolyPolyIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : Plane k d}

theorem linear_recurrence_eq_of_matrix_det_lem (hF : IsSeparableNatDegEventuallyPred) (hD : CoreArithmeticNs412) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hu : MatrixLinearNs1476 φ f u)
    {b e : Fin k → A} (hb : LinearRecurrenceNs4 φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → matrixMatrixDef_4 φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * matrixMatrixDef_4 φ b T = c * (coeff_le_lem_2 u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_58 hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, h_step_hyp_7510, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, prop_fld_290⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * coeff_le_lem_2 u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := h_step_hyp_7510 b e M T he
      rw [hg T (H.card_ncard_eq_lem_10 hT), prop_fld_290 T (H.card_ncard_eq_lem_10 hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (deg_nat_deg_eq_lem_16 _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [prop_fld_290 T (H.card_ncard_eq_lem_10 hT), ← mul_assoc, h₂]

theorem det_ne_zero_of_matrix_separable_lem (hF : IsSeparableNatDegEventuallyPred) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hu : MatrixLinearNs1476 φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_58 hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := inj_eq_of_ncard_lem hk (H.card_ncard_eq_lem_10 hT)
  have hm : ∀ i, w i ∈ matrix_linear_nonempty_lem_12 φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (matrix_det_eq_of_sum_lem hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
