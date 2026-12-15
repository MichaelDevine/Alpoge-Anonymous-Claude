module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854SumLePrime
public import Proofs.MatrixLinear.CoreArithmeticNs2854MatrixLtPred22
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegralPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}

theorem sum_le_of_prime_lem_6 (v : Place (M.Sub Unit)) (ib : CoreArithmeticStruct330 M v.T)
    (hib : ∀ S : M.Sub Unit, ib.IsPolynomialRingsExistsPred102 S = v.IsPolynomialRingsExistsPred102 S) {P : ℕ} (hP : P.Prime) (h_le_hyp_8720 : v.T.MatrixLinearNs P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toConvexMeasureNs1682.X) (hx : v.convex_measure_eq_lem_7024 x = 0) {φ : ℝ} (hxb : v.T.Bounded2 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : CoreArithmeticNs2430 M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.convex_measure_eq_lem_120 (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.convex_measure_eq_lem_120 (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.matrix_linear_le_lem_12) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have abs_sum_le_lem_246 : v.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x.pt.1 = 0 := hx
  have core_arithmetic_exists_lem_630 : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.convex_measure_eq_lem_120 p).step a = (h.step a).convex_measure_eq_lem_120 p := fun p a =>
    ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.convex_measure_eq_lem_120 p).step).Finite := fun p =>
    (h.fin.image fun B => B.convex_measure_eq_lem_120 p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (core_arithmetic_exists_lem_630 p a).symm⟩)
  have core_arithmetic_eq_zero_lem_46 : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊥) x.pt.1 = 0 := by
    rw [Place.matrix_eq_lem_1346]
    exact Closed2.card_abs_eq_zero_lem_12 hxL
  have h_prime_spectrum_val_lt_hyp : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊤) x.pt.1 = 0 := by
    rw [Place.core_arithmetic_eq_lem_14748]
    have h4 := Closed2.card_mem_lem_6 (ι := Unit) hxL
    rw [Closed2.matrix_mem_lem_262] at h4
    rw [h4, abs_sum_le_lem_246]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ((h.convex_measure_eq_lem_120 p).step a)) x.pt.1 :=
    fun p => by
      have h5 := ConvexMeasureNs2080.integrable_le_lem_12 (f := fun S => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) x.pt.1) core_arithmetic_eq_zero_lem_46 (hfin p)
      simpa [h_prime_spectrum_val_lt_hyp] using h5
  have h_step_hyp_9888 : ∀ p : 𝔽 × 𝔽, v.b (h.convex_measure_eq_lem_120 p) x = ∫ a, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ((h.convex_measure_eq_lem_120 p).step a)) x.pt.1 := fun p =>
    v.integral_eq_lem_404 _ (hfin p) x hx
  have matrix_linear_exists_lem_288 : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ((h.convex_measure_eq_lem_120 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ((h.convex_measure_eq_lem_120 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).matrix_linear_le_lem_12 := by
    intro a
    obtain ⟨G, -, hGf, -, h_eq_hyp_7670⟩ := matrix_linear_eq_lem_1194 (h.step a) (h.deg a)
    have core_arithmetic_eq_lem_23628 := sum_le_of_prime_lem_32 ib G hP h_le_hyp_8720 hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, h_eq_hyp_7670] at core_arithmetic_eq_lem_23628
    simp only [core_arithmetic_exists_lem_630]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).matrix_linear_le_lem_12) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).matrix_linear_le_lem_12 := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (ConvexMeasureNs2026.ConvexMeasureNs2050.integrable_mono_eq_lem h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => matrix_linear_exists_lem_288 a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.convex_measure_eq_lem_120 (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ((h.convex_measure_eq_lem_120 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => h_step_hyp_9888 _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.convex_measure_eq_lem_120 (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ((h.convex_measure_eq_lem_120 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => h_step_hyp_9888 _
  have matrix_linear_eq_lem_5466 : h.matrix_linear_le_lem_12 = ∫ a, (h.step a).matrix_linear_le_lem_12 := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.matrix_linear_le_lem_12) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).matrix_linear_le_lem_12 := by rw [matrix_linear_eq_lem_5466]; ring
  rw [e0, e1]
  linarith

theorem convex_measure_le_of_prime_lem_36 (v : Place (M.Sub Unit)) (ib : CoreArithmeticStruct330 M v.T)
    (hib : ∀ S : M.Sub Unit, ib.IsPolynomialRingsExistsPred102 S = v.IsPolynomialRingsExistsPred102 S) {P : ℕ} (hP : P.Prime) (h_le_hyp_8720 : v.T.MatrixLinearNs P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toConvexMeasureNs1682.X) (hx : v.convex_measure_eq_lem_7024 x = 0) {φ : ℝ} (hxb : v.T.Bounded2 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : CoreArithmeticNs2430 M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.convex_measure_eq_lem_120 (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.convex_measure_eq_lem_120 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.matrix_linear_le_lem_12 := by
  classical
  have hs := sum_le_of_prime_lem_6 v ib hib hP h_le_hyp_8720 hK x hx hxb hφ h v₀ v₁
  have coeff_ne_zero_of_val_lem : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, prop_fld_236, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.convex_measure_eq_lem_120 (((v₀ + P * j : ℤ) : 𝔽), 1)) x) coeff_ne_zero_of_val_lem
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.convex_measure_eq_lem_120 (((v₁ + P * j : ℤ) : 𝔽), 1)) x) coeff_ne_zero_of_val_lem
  refine ⟨j₀, Finset.mem_range.1 prop_fld_236, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have convexMeasureDef_642 := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at convexMeasureDef_642 l1
  have matrix_eq_zero_lem_168 : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc matrix_eq_zero_lem_168
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.convex_measure_eq_lem_120 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.matrix_linear_le_lem_12) =
      2 ^ (K - 1) * v.b (h.convex_measure_eq_lem_120 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.matrix_linear_le_lem_12) :=
    mul_add _ _ _
  linarith

end AnalyticZeroFree.Field.CoreArithmeticNs2854
