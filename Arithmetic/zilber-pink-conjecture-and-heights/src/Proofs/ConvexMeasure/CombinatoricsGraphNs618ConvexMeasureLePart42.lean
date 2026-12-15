module
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.CoreArithmetic.FieldCoreArithmetic1148
public import Proofs.MatrixLinear.FieldMatrixLinearEqPart4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart27
public import Proofs.CoreArithmetic.FieldConvexMeasureLe
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableEq138
public import Proofs.ConvexMeasure.FieldIntegrableEq136

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem convex_measure_le_of_sum_lem_16 {ι : O →+* PrimeZmodPrimeStruct P} {PolynomialRingsNs1156 : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)} (Z : CoreArithmeticNs2216 B ι PolynomialRingsNs1156) {k : ℕ}
    (D : Data2 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator 1 a +
        2 * R * Z.nat_deg_exists_lem (D.matrixLinearDef_38.step a) ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.zmod_le_of_sum_lem_2 Z (D.matrixLinearDef_38.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := core_arithmetic_le_lem_2912 B.convex_measure_eq_lem_1214 (D.matrixLinearDef_38.step a)
    have norm_le_lem_540 : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have h_step_hyp_30152 := Z.val_eq_zero_lem_16 (D.matrixLinearDef_38.deg a) ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q
    have hsum : ∑ i : Fin q, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.PolynomialRingsNs1248 : ℝ)) with h1 | h1
      · rw [core_arithmetic_le_lem_3454 D h1]
        exact Finset.sum_eq_zero fun i _ => B.convex_measure_eq_zero_lem_770 _ _
      · have h2 : (D.PolynomialRingsNs1248 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [core_arithmetic_lt_lem_900 D h2]
        exact Finset.sum_eq_zero fun i _ => B.convex_measure_eq_zero_lem_34 _ _
    rw [hsum]
    positivity

theorem integral_le_lem_70 {ι : O →+* PrimeZmodPrimeStruct P} {PolynomialRingsNs1156 : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)} (Z : CoreArithmeticNs2216 B ι PolynomialRingsNs1156) {k : ℕ}
    (D : Data2 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * Z.CoreArithmeticNs28 D.matrixLinearDef_38 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q) / q := by
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.integrable_eq_lem_138 D.matrixLinearDef_38 _ _
  have h_lin_indep_hyp_28 : Integrable ((Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator 1 a :=
    h_lin_indep_hyp_28.const_mul _
  have h_step_hyp_30152 : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.nat_deg_exists_lem (D.matrixLinearDef_38.step a) ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q :=
    (Z.integrable_eq_of_zmod_lem D.matrixLinearDef_38 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * Z.CoreArithmeticNs28 D.matrixLinearDef_38 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator 1 a +
            2 * R * Z.nat_deg_exists_lem (D.matrixLinearDef_38.step a) ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add h_step_hyp_30152)
            fun a => B.convex_measure_le_of_sum_lem_16 Z D u hq R a
      _ = 4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * Z.CoreArithmeticNs28 D.matrixLinearDef_38 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q := by
          rw [integral_add hind h_step_hyp_30152, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.PolynomialRingsNs1248 := Nat.cast_nonneg _; linarith),
            CoreArithmeticNs2216.CoreArithmeticNs28]
          ring
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le coeff_ne_zero_of_val_lem (f := fun i : Fin q =>
      ∫ a, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * Z.CoreArithmeticNs28 D.matrixLinearDef_38 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ polynomial_rings_eq_lem_1442.ne']
      exact hsum)
  exact ⟨i, hi⟩

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
