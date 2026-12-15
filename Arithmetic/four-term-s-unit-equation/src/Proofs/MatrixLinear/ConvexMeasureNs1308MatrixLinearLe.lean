module

public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

section CoreArithmeticNs2430
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_le_lem_470 {z : M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z R) : ConvexMeasureExactNs z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem matrix_linear_le_lem_706 (hM : M.mass_2 = 1) (R : ℕ) (z : M.F) : dist z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R z) ≤ dist z (z.convex_measure_le_lem_8 R) + 1 := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.convex_measure_le_lem_8 R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, ConvexMeasureNs2026.convex_measure_eq_lem_3002] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (z.convex_measure_le_lem_8 R)

def injDef_66 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : ConvexMeasureNs2026.Data2 M k where
  g v := ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K)
  det v := det_inj_ne_zero_lem_2 (c v)
  IsMatrixLePred24 := convex_measure_ne_of_inj_lem h
  z v := ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (z v)
  R _ := R
  int v := ConvexMeasureNs2026.convex_measure_eq_lem_1544 R (z v)

variable [Infinite K] {hM : M.mass_2 = 1}

theorem matrix_linear_ne_zero_lem_48 (hM : M.mass_2 = 1) {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) : D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ (D.PolynomialRingsNs1248 : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1))
  have fib : ∀ p ≠ 0, norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _), ← D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp, ← D.matrixLinearDef_38.matrix_linear_le_lem_1108 pt]
  have con : ∀ v, D.matrixLinearDef_38.matrixDef_630 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (ConvexMeasureNs2026.matrix_linear_le_lem_220 (D.det v) D.matrixLinearDef_38 _ _ (D.int v)).2.trans ((le_abs_self _).trans ((abs_le_lem_606 _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((matrix_linear_le_lem_470 (D.int v)).abs_le_lem_2132 hM).1 (convex_measure_eq_zero_lem_728 _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.convex_measure_eq_lem_2138
  rw [ConvexMeasureNs2026.Data2.PolynomialRingsLemmasNs, D.matrixLinearDef_38.matrix_linear_le_lem_1108 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← ConvexMeasureNs2026.Data2.PolynomialRingsNs1248] at sum
  nlinarith [sq_nonneg (D.PolynomialRingsNs1248 - 2 * N)]

theorem matrix_linear_ne_lem_50 (L : ConvexMeasureNs832 M hM) {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) : ∃ h : FilteredRingGrading L.S,
    (∀ s, L.artin_galois_eventually_lem_124 s h = D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1)) ∧ ConvexMeasureExactNs h D.PolynomialRingsNs1248 ∧ L.integralDef_50 h ≠ ∞ ∧ (L.integralDef_50 h).toReal ≤ (D.PolynomialRingsNs1248 : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.artin_galois_eventually_lem_124 s h = D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := fun s => FilteredRingGrading.ext (funext (ev s))
  refine ⟨h, fib, (L.convex_measure_iff_lem_138 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact matrix_linear_le_lem_470 (D.convex_measure_eq_lem_882 (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (matrix_linear_ne_zero_lem_48 hM D)))
end CoreArithmeticNs2430

theorem matrix_linear_ne_of_prime_inj_lem {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).convex_measure_le_lem_8 R) ≤ τ)
    (hβ : ∀ s, dist (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : FilteredRingGrading L.S, ConvexMeasureExactNs χ R ∧ L.integralDef_50 χ ≠ ∞ ∧ (L.integralDef_50 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.artin_galois_eventually_lem_124 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := injDef_66 _ hc R fun v : Fin k => Φ (v : ℕ)
  have PolynomialRingsNs1248 : (D.PolynomialRingsNs1248 : ℝ) = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D, injDef_66]
  obtain ⟨h, fib, range, fin, dg⟩ := matrix_linear_ne_lem_50 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [PolynomialRingsNs1248, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.abs_ne_zero_lem_36]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.abs_ne_zero_lem_36, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [PolynomialRingsNs1248]; ring)
  · have IsSumZmodLePred8 : dist (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) D.z s) (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (sum_le_lem_792 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (matrix_linear_le_lem_706 hM R _).trans (add_le_add_left (clip _) 1)
    have matrix_linear_mem_of_submodule_lem_224 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.abs_eq_lem_912, fib, ← convex_measure_eq_lem_7674 p hc hM D (fun _ => rfl) s, matrix_linear_mem_of_submodule_lem_224, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) D.z s)
      (IsConvexMeasureExistsPred82 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
