import Proofs.MatrixLinear.ConvexMeasureNs64MatrixLinearLe
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart12
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart6

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_sum_eventually_lem_4 (hA : IsLogLePred30 d C) (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧
        (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤
        s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254 *
          (∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 (8 * C) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1590 C),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s hC h1 k E R Q hQ hR hg
        hH hk hR'
  refine (log_sum_le_lem_76 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ logDef_2 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold logDef_2
    positivity
  calc (k + 1) * logDef_2 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact convex_measure_le_lem_2344 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_dvd_of_log_lem (C₁ : ℝ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
        Real.log Q ≤ C₁ * s.J →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_436 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 (2 * C₁ + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3184 C₁),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s hn hC h2 ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ k Q hQ hk diff_on_diff_exists_lem_8
  have hl : 0 < s.lam := by linarith
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, ConvexMeasureNs2124 (s.convexMeasureDef_126 2) fun p : PolynomialRingsNs922 C₀ s.J =>
      ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine ConvexMeasureNs2124.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 (by omega) ?_
    have core_arithmetic_eq_lem_15176 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_le_hyp_4776)
    have abs_sum_le_lem_246 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.convexMeasureDef_126 2 * s.J ^ 9 := by
      rw [Sc.convexMeasureDef_126, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num)
    have h₃ : 0 ≤ s.convexMeasureDef_126 2 := by unfold Sc.convexMeasureDef_126; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.convexMeasureDef_126 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (ConvexMeasureNs2124.convex_measure_eq_lem_962 one).mono ?_ fun _ h => h
  calc k * s.convexMeasureDef_126 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.convexMeasureDef_126; gcongr
    _ = s.convexMeasureDef_126 1 := by unfold Sc.convexMeasureDef_126; field_simp
include hA
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
