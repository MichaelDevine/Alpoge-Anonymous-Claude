import Proofs.WittSubspace.Subspace2FinrankExpNorm
import Proofs.CombinatoricsGraph.Subspace2LogHeightEq
import Proofs.LinearRecurrence.PositivityAbsLe2324
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphLe

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem finrank_nat_deg_le_of_coeff_lem_4 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, wittSubspaceDef_416 (q.coeff i) ≤ h) {y : ℂ}
    (hy : (q.map σ).eval y = 0) :
    ‖y‖ ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
  have hG : (1 : ℝ) ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q.natDegree])
      (one_le_pow₀ (by norm_num))
  by_cases hy1 : ‖y‖ ≤ 1
  · exact hy1.trans hG
  have hy0 : y ≠ 0 := fun h0 => hy1 (by simp [h0])
  letI : Invertible y := invertibleOfNonzero hy0
  have hr : q.reverse ≠ 0 := mt reverse_eq_zero.1 hq
  have h_mvpoly_poly_hyp_12 : ∀ i, wittSubspaceDef_416 (q.reverse.coeff i) ≤ h := fun i => by
    rw [coeff_reverse]
    exact hh _
  have h_step_hyp_59334 : (q.reverse.map σ).eval y⁻¹ = 0 := by
    rw [eval_map]
    have h1 := (eval₂_reverse_eq_zero_iff σ y q).2 (by rwa [eval_map] at hy)
    simpa [invOf_eq_inv] using h1
  have hb := witt_subspace_eq_lem_1238 K σ q.reverse h hr h_mvpoly_poly_hyp_12 y⁻¹ (inv_ne_zero hy0) h_step_hyp_59334
  have hpos : 0 < ((q.reverse.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [norm_inv, one_div, inv_le_inv₀ hpos hy'] at hb
  have IsPolyCoeffNatDegLePred6 : (q.reverse.natDegree : ℝ) + 1 ≤ (q.natDegree : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (reverse_natDegree_le q) 1
  calc ‖y‖ ≤ _ := hb
    _ ≤ _ := by gcongr

theorem core_arithmetic_ne_zero_of_finrank_coeff_lem_2 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, wittSubspaceDef_416 (q.coeff i) ≤ h) {x : ℝ}
    (hx : ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) < x) :
    q.eval₂ σ (x : ℂ) ≠ 0 := by
  intro h0
  have h1 := finrank_nat_deg_le_of_coeff_lem_4 σ hq hh (y := (x : ℂ)) (by rwa [eval_map])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self x]

theorem core_arithmetic_le_of_abs_lem_38 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D₀ h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (j : K)
    (hc : ∀ i, wittSubspaceDef_416 ((c i).eval j) ≤ h) :
    wittSubspaceDef_416 ((linearRecurrenceDef_60 D₀ c e).eval j) ≤
      linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 s D₀) ^ s) (linearRecurrenceDef_234 s D₀) (polyMatrixDef s m D₀ h) := by
  rw [coeff_nat_deg_eq_lem_34]
  have hH := (card_eq_lem_588 K (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (linearRecurrenceDef_234 s D₀)
    (polyMatrixDef s m D₀ h) (matrixCoeffDef_22 D₀ (fun i => (c i).eval j) e)
    (nat_deg_le_lem_44 D₀ _ e) (coeff_le_of_abs_lem D₀ h _ e he hc)).1
  have hcard : Fintype.card (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) = (2 * linearRecurrenceDef_132 s D₀) ^ s := by simp
  rw [hcard] at hH
  exact hH _ _

end Arithmetic2.Roth.Positivity
