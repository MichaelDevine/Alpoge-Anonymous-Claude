module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.CoreArithmetic.FieldMatrixMatrixLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart23
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe920

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ArtinGaloisNs1710
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem card_le_lem_990 {k : ℕ} (R : Fin k → ℕ) : Fintype.card (CoreArithmeticFieldNs48.ConvexMeasureNs1754 R) = 2 * ∑ v, R v := by
  simp [CoreArithmeticFieldNs48.ConvexMeasureNs1754, Fintype.card_sigma, Finset.mul_sum]

theorem log_abs_le_lem_158 {artinGaloisDef_1328 d H : ℝ} (prop_fld_2202 : 1 ≤ artinGaloisDef_1328) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (artinGaloisDef_1328 * (2 * H) ^ (e - 1)) + 3 * coreArithmeticDef_2634 (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log artinGaloisDef_1328 + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have h_le_hyp_10524 : 2 ≤ 2 * H * n := by nlinarith
  have h_step_hyp_6306 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) h_le_hyp_10524
  have h_le_hyp_6862 : 0 ≤ Λ := polynomial_rings_mem_of_mvpoly_poly_lem_170.le.trans h_step_hyp_6306
  have h_lt_hyp_716 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have h_ne_zero_hyp_500 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  have h_log_le_hyp_800 : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log artinGaloisDef_1328 / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg h_ne_zero_hyp_500 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have polynomial_rings_eq_lem_496 : 0 ≤ b := div_nonneg h_log_le_hyp_800 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have hca : Real.log artinGaloisDef_1328 = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have h_card_le_hyp_218 : Real.log artinGaloisDef_1328 ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left h_step_hyp_6306 ha0
  have h_le_hyp_7794 : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left h_step_hyp_6306 polynomial_rings_eq_lem_496
  have hsplit : (80 + 20 * (Real.log artinGaloisDef_1328 + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have h_log_hyp_282 : Real.log (artinGaloisDef_1328 * (2 * H) ^ (e - 1)) = Real.log artinGaloisDef_1328 + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have h_lt_hyp_1600 : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have val_fld_5822 : Real.log (artinGaloisDef_1328 * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [h_log_hyp_282]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul h_lt_hyp_1600 hlH h_lt_hyp_716 (by positivity)
    linarith
  have h_le_hyp_12986 : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have h_eq_hyp_1320 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have val_fld_6406 : coreArithmeticDef_2634 (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold coreArithmeticDef_2634
    exact mul_le_mul h_le_hyp_12986 hlm (Real.log_nonneg (by linarith)) (by positivity)
  have val_fld_5644 : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have h_step_hyp_38248 : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul val_fld_5644 h_le_hyp_7794 h_log_le_hyp_800 (by positivity)
    linarith
  have h_le_hyp_14072 : ((2 * n : ℕ) : ℝ) * Real.log (artinGaloisDef_1328 * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left val_fld_5822 (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h_le_hyp_9970 : 0 ≤ a * Λ := mul_nonneg ha0 h_le_hyp_6862
  have h_step_hyp_60220 : 0 ≤ b * Λ := mul_nonneg polynomial_rings_eq_lem_496 h_le_hyp_6862
  have linear_recurrence_eq_lem_486 : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn h_le_hyp_9970
  have linear_recurrence_eq_lem_500 : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn h_step_hyp_60220
  have linear_recurrence_eq_lem_320 : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn h_le_hyp_6862
  have linear_recurrence_eq_lem_844 : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have linear_recurrence_eq_lem_372 : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have core_arithmetic_le_lem_5742 : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have core_arithmetic_le_lem_5916 : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have core_arithmetic_le_lem_306 : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at h_le_hyp_14072
  rw [core_arithmetic_le_lem_5916] at h_step_hyp_38248
  rw [core_arithmetic_le_lem_306]
  have h_step_hyp_55402 : 3 * coreArithmeticDef_2634 (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← core_arithmetic_le_lem_5742]; linarith
  linarith

theorem sum_le_of_coprime_lem : ∃ c : ℝ, ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (s : Finset (CoreArithmeticNs226 L)) (x : CoreArithmeticNs226 L → ℝ),
    (∀ p ∈ s, ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k, E.ArtinGaloisNs1788 p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e))) →
    ∑ p ∈ s, x p * h.galoisLogCardDef p ≤
      2 * E.PolynomialRingsNs1248 * (∑ v, h.height_2 (E.z v) + c * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
  classical
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hN⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log artinGaloisDef_1328 + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, val_fld_4140⟩ := ArtinGaloisNs2636.sum_le_lem_920 h E
  set c := 80 + 20 * (Real.log artinGaloisDef_1328 + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), ∀ g : CoreArithmeticNs226 L → ℝ,
      (∀ p ∈ s, ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k, E.ArtinGaloisNs1788 p E' ∧
        g p = ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) →
      ∑ p ∈ s, g p * h.galoisLogCardDef p ≤ ∑ v, h.height_2 (E.z v) + c * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
    intro e he g hg
    obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := Finset.mem_Icc.1 he
    have h_step_hyp_12358 := hN (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (core_arithmetic_le_of_matrix_lem_70 E.submoduleZmodDef_2 E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le prop_fld_2202 (one_le_pow₀ (by linarith))
    have hm := h.log_card_le_of_matrix_prime_lem_2 (CoreArithmeticFieldNs48.lam E.z E.R) hW (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e) hN1 h_step_hyp_12358
      (s.image fun p => p.1.P)
    rw [card_le_lem_990, Fintype.card_fin] at hm
    have h_finrank_eq_hyp_24 := log_abs_le_lem_158 (d := (Fintype.card h.D : ℝ)) prop_fld_2202 core_arithmetic_eq_lem_3242 hH (n := E.PolynomialRingsNs1248) he1 matrix_linear_eq_lem_6442
    set T := s.image fun p : CoreArithmeticNs226 L => p.1.P with hT
    have h_step_hyp_26934 : ∑ p ∈ s, g p * h.galoisLogCardDef p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : CoreArithmeticNs226 L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.galoisLogCardDef, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (ArtinGaloisNs614.sum_le_of_prime_lem_36 h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e)))
            (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 ⊤ (h.e (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) (CoreArithmeticFieldNs48.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e)))
            (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 ⊤ (h.e (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) (CoreArithmeticFieldNs48.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h_eq_hyp_1778 : E.PolynomialRingsNs1248 = ∑ v, E.R v := rfl
    rw [← h_eq_hyp_1778] at hm
    rw [h_step_hyp_26934]
    linarith
  set g : ℕ → CoreArithmeticNs226 L → ℝ := fun e p =>
    if hp : p ∈ s then ConvexMeasureNs826.matrixLinearDef_900 ((hx p hp).choose.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) else 0 with h_step_hyp_44526
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = ConvexMeasureNs826.matrixLinearDef_900 ((hx p hp).choose.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
    intro e p hp
    simp [h_step_hyp_44526, hp]
  calc ∑ p ∈ s, x p * h.galoisLogCardDef p = ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), ∑ p ∈ s, g e p * h.galoisLogCardDef p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248),
          (∑ v, h.height_2 (E.z v) + c * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.PolynomialRingsNs1248 * (∑ v, h.height_2 (E.z v) + c * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end ArtinGaloisNs1710

end AnalyticZeroFree.Field
