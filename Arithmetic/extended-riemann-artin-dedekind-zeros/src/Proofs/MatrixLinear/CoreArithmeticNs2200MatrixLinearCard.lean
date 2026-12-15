module

public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConeConvexMeasureNs2250
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem matrix_linear_prop_of_card_zmod_lem (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (t : ℝ≥0) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, t * a m μ = t * c m μ ∨
      (2 * μ / N.card ≤ ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ∧
        ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ≤ μ))
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => zmodDef_164 S n (t • a) (t • c) E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • zmodDef_164 S n (t • a - IsCardLePred66 N.card (t • a) (t • c))
          (t • c + IsCardLePred66 N.card (t • a) (t • c)) E₁ E₂ s ⊞₂ zmodDef_6 p N y s := by
  have h_le_hyp_14182 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (t • c) i μ ≤ (t • a) i μ ∧ (t • a) (i + 1) μ ≤ (t • c) i μ := by
    intro i μ hμ
    obtain ⟨h1, h2⟩ := hac i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 t.2, mul_le_mul_of_nonneg_left h2 t.2⟩
  exact convex_measure_prop_of_card_zmod_lem_4 S hW (ha.smul t) (hc.smul t) h_le_hyp_14182 hk hd hE IsConvexMeasureExistsPred82 hy s

theorem zmod_eq_lem_152 {b e : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (wi : ℤ)
    (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    zmodDef_164 S n b e E₁ E₂ (((wi : ZMod p) + (a : ZMod p)⁻¹ : ZMod p) : OnePoint (ZMod p)) =
      primeZmodDef_20 S n b (fun ω => (a : ZMod (p ^ n)) * (E₁ ω + (wi : ZMod (p ^ n)) * E₂ ω) + E₂ ω) ⊞₂
        primeZmodDef_20 S n e E₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : towerBound → ZMod (p ^ 0)), primeZmodDef_20 S 0 c F = 0 := by
      intro c F
      simp [primeZmodDef_20, core_arithmetic_prop_lem_1546]
    simp only [zmodDef_164, convexMeasureDef_462, h0]
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have hc : ∀ x : ZMod (p ^ n), zmodZmodDef_58 p 0 x = ZMod.castHom hdvd (ZMod p) x := by
    intro x
    rw [AnalyticZeroFree.Cone.bij_zmod_eq_lem_6, ZMod.castHom_apply, ZMod.cast_eq_val]
  apply convex_measure_eq_of_zmod_lem_466 S hb he hint hE
  refine ⟨!![(a : ZMod (p ^ n)), (a : ZMod (p ^ n)) * (wi : ZMod (p ^ n)) + 1; 0, 1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    apply AnalyticZeroFree.Cone.prime_eq_of_zmod_lem
    rw [hc, map_natCast]
    exact ha
  · funext ω
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    ring
  · funext ω
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
  · refine ⟨Units.mk0 (a : ZMod p) ha, fun ω => ?_⟩
    have hai : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [absZmodDef_14, hc, map_add, map_mul, map_natCast, map_intCast, Units.val_mk0, ZMod.natCast_zmod_val]
    linear_combination (-(ZMod.castHom hdvd (ZMod p) (E₂ ω))) * hai

end ArtinDedekindLSeries.CoreArithmeticNs2200
