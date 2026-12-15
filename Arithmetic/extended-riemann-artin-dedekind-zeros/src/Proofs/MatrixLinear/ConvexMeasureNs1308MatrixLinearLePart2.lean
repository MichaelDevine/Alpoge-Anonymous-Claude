module

public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

section CoreArithmeticNs2430
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_le_lem_470 {z : M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z R) : ConvexMeasureExactNs z R := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem matrix_linear_le_lem_706 (hM : M.mass_2 = 1) (R : ℕ) (z : M.F) :
    dist z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R z) ≤ dist z (z.convex_measure_le_lem_8 R) + 1 := by
  have h_eq_hyp_7540 : dist (z.convex_measure_le_lem_8 R) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R z) ≤ 1 := by
    have := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (z.convex_measure_le_lem_8 R)
    rwa [show mass_2 (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.convex_measure_le_lem_8 R) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R z)]

def injDef_66 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    ConvexMeasureNs2026.Data2 M k where
  g v := ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K)
  det v := det_inj_ne_zero_lem_2 (c v)
  IsMatrixLePred24 := convex_measure_ne_of_inj_lem h
  z v := ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (z v)
  R _ := R
  int v := ConvexMeasureNs2026.convex_measure_eq_lem_1544 R (z v)

variable [Infinite K] {hM : M.mass_2 = 1}

theorem matrix_linear_ne_zero_lem_48 (hM : M.mass_2 = 1) {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) :
    D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ (D.PolynomialRingsNs1248 : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0))
  have h_step_hyp_26934 : ∀ p : K × K, p ≠ 0 → norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) = N := fun p hp =>
    (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [← D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp, D.matrixLinearDef_38.matrix_linear_le_lem_1108 p₀])
  have hcon : ∀ v, D.matrixLinearDef_38.matrixDef_630 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (ConvexMeasureNs2026.matrix_linear_le_lem_220 (D.det v) D.matrixLinearDef_38 _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((abs_le_lem_606 _ _).trans ?_))
    rw [h_step_hyp_26934 _ hp]
    exact mul_le_mul_of_nonneg_right ((matrix_linear_le_lem_470 (D.int v)).abs_le_lem_2132 hM).1 (convex_measure_eq_zero_lem_728 _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← ConvexMeasureNs2026.Data2.PolynomialRingsNs1248] at hsum
  have IsPolyCoeffNatDegLePred6 := D.convex_measure_eq_lem_2138
  rw [ConvexMeasureNs2026.Data2.PolynomialRingsLemmasNs, D.matrixLinearDef_38.matrix_linear_le_lem_1108 p₀] at IsPolyCoeffNatDegLePred6
  nlinarith [sq_nonneg ((D.PolynomialRingsNs1248 : ℝ) - 2 * N)]

theorem matrix_linear_ne_lem_50 (L : ConvexMeasureNs832 M hM) {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) : ∃ h : FilteredRingGrading L.S,
    (∀ s, L.artin_galois_eventually_lem_124 s h = D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)) ∧ ConvexMeasureExactNs h D.PolynomialRingsNs1248 ∧ L.integralDef_50 h ≠ ∞ ∧
      (L.integralDef_50 h).toReal ≤ (D.PolynomialRingsNs1248 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466, -⟩ := L.hn D
  have h_step_hyp_26934 : ∀ s, L.artin_galois_eventually_lem_124 s h = D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := fun s => FilteredRingGrading.ext (funext (matrix_linear_eq_of_mvpoly_poly_lem_12 s))
  have hle : L.integralDef_50 h ≤ ENNReal.ofReal ((D.PolynomialRingsNs1248 : ℝ) ^ 2 / 4) :=
    matrix_linear_eq_lem_5466.trans (ENNReal.ofReal_le_ofReal (matrix_linear_ne_zero_lem_48 hM D))
  refine ⟨h, h_step_hyp_26934, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.convex_measure_iff_lem_138 0, h_step_hyp_26934]
  exact matrix_linear_le_lem_470 (D.convex_measure_eq_lem_882 (by simp))
end CoreArithmeticNs2430

theorem matrix_linear_ne_of_prime_inj_lem {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1}
    (L : ConvexMeasureNs832 M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).convex_measure_le_lem_8 R) ≤ τ)
    (hβ : ∀ s, dist (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : FilteredRingGrading L.S, ConvexMeasureExactNs χ R ∧ L.integralDef_50 χ ≠ ∞ ∧ (L.integralDef_50 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.artin_galois_eventually_lem_124 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := injDef_66 _ hc R fun v : Fin k => Φ (v : ℕ)
  have h_eq_hyp_1778 : (D.PolynomialRingsNs1248 : ℝ) = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D, injDef_66]
  obtain ⟨h, h_step_hyp_26934, h_step_hyp_5486, hfin, matrix_linear_eq_lem_5466⟩ := matrix_linear_ne_lem_50 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [h_eq_hyp_1778, hk'.ne'] using h_step_hyp_5486.smul (k : ℝ≥0)⁻¹
  · rw [L.abs_ne_zero_lem_36]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.abs_ne_zero_lem_36, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact matrix_linear_eq_lem_5466.trans_eq (by rw [h_eq_hyp_1778]; ring)
  · have val_fld_5684 := (sum_le_lem_792 p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((matrix_linear_le_lem_706 hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at val_fld_5684
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.abs_eq_lem_912, h_step_hyp_26934, ← convex_measure_eq_lem_7674 p hc hM D (fun _ => rfl) s, hΦ, CoreArithmeticNs3666.convex_measure_eq_zero_lem,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) D.z s)
      (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
