module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart70
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear314Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2930

theorem artin_galois_eq_lem_8786 (sc : CoreArithmeticNs3364) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2) γ = IsPrimeSumIntegralNeZeroPred sc.n (Function.extend pos IsComplexAnalyticMemPred2 0 γ) := by
  unfold CombinatoricsGraphNs232.sumDef_86
  rw [Finset.sum_eq_single σ]
  · simp [CombinatoricsGraphNs232.artinGaloisDef_306]
  · intro τ' _ h
    simp [CombinatoricsGraphNs232.artinGaloisDef_306, h, IsPrimeSumIntegralNeZeroPred]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem artin_galois_eq_zero_lem_666 (n : ℕ) : IsPrimeSumIntegralNeZeroPred n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [IsPrimeSumIntegralNeZeroPred]

theorem sum_eq_of_inj_lem_24 (sc : CoreArithmeticNs3364) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2) γ = ∑ α, IsPrimeSumIntegralNeZeroPred sc.n (IsComplexAnalyticMemPred2 α) := by
  simp only [artin_galois_eq_lem_8786]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      IsPrimeSumIntegralNeZeroPred sc.n (Function.extend pos IsComplexAnalyticMemPred2 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact artin_galois_eq_zero_lem_666 sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem artin_galois_eq_zero_of_inj_lem_2 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : CoreArithmeticNs2422) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (fun α => IsLogExpNeZeroPred g (iA α) Q) i m μ = 0 ∨
      CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (fun α => IsLogExpNeZeroPred g (iA α) Q) i m μ = 1 := by
  unfold CombinatoricsGraphNs232.artinGaloisDef_306
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact artin_galois_eq_zero_lem_440 g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem inj_prop_lem {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem core_arithmetic_le_lem_4212 {val_fld_3224 T N : ℝ} (hT : T = val_fld_3224 ^ 30) (h_coeff_sum_eq_hyp : 100 ≤ val_fld_3224) (hN : N ≤ val_fld_3224 ^ 4) :
    N * (T ^ 5)⁻¹ ≤ val_fld_3224 ^ (-146 : ℤ) := by
  have h0 : 0 < val_fld_3224 := by linarith
  subst hT
  have e : val_fld_3224 ^ (-146 : ℤ) = val_fld_3224 ^ 4 * ((val_fld_3224 ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {val_fld_3224 : ℝ} (h_coeff_sum_eq_hyp : 100 ≤ val_fld_3224) :
    0 ≤ val_fld_3224 ^ (-146 : ℤ) ∧ 2 * val_fld_3224 ^ (-146 : ℤ) ≤ val_fld_3224 ^ (-145 : ℤ) ∧ val_fld_3224 ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < val_fld_3224 := by linarith
  have hp : 0 < val_fld_3224 ^ (-146 : ℤ) := zpow_pos h0 _
  have e : val_fld_3224 ^ (-145 : ℤ) = val_fld_3224 * val_fld_3224 ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem artin_galois_le_lem_1944 {val_fld_3224 : ℝ} (h_coeff_sum_eq_hyp : 100 ≤ val_fld_3224) : val_fld_3224 ^ 2 + 1 ≤ val_fld_3224 ^ 6 := by
  have a2 : 1 ≤ val_fld_3224 ^ 2 := by nlinarith
  have a3 : val_fld_3224 ^ 6 = val_fld_3224 ^ 2 * val_fld_3224 ^ 4 := by ring
  have polynomial_rings_le_lem_1128 : 2 ≤ val_fld_3224 ^ 4 := by nlinarith
  nlinarith

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem sum_le_lem_478 : ∑ α, IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α) ≤ val_fld_3224 ^ 2 := by
  calc ∑ α, IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α) ≤ ∑ _α : κ, val_fld_3224 := Finset.sum_le_sum fun α _ => convex_measure_le_lem_3860 K α
    _ = Fintype.card κ * val_fld_3224 := by simp
    _ ≤ val_fld_3224 * val_fld_3224 := mul_le_mul_of_nonneg_right K.card (by linarith [K.prop_fld_1224])
    _ = val_fld_3224 ^ 2 := by ring

theorem abs_sum_le_of_inj_card_lem {pos' : κ → ν} (Λ' : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers (CombinatoricsGraphNs232.artinGaloisDef_306 pos' σ (artinGaloisDef_364 K)) (sc.T ^ 5)⁻¹)
    (h_lt_hyp_1972 : Function.Injective pos') (hX : MatrixLinearNs1134 fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4) :
    |norm_integral_eq_of_measurable_lem (Λ'.IsConvexMeasureExistsPred2 X) ^ 2 - ∑ α, IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α)| ≤ val_fld_3224 ^ (-146 : ℤ) := by
  have h := Λ'.card_abs_sum_le_lem_30 σ (fun γ τ' h => by simp [CombinatoricsGraphNs232.artinGaloisDef_306, h])
    (fun γ m μ => artin_galois_eq_zero_of_inj_lem_2 h_lt_hyp_1972 σ g K.iA (artinGaloisDef_1616 p) (γ, σ) m μ) hX
  rw [sum_eq_of_inj_lem_24 sc h_lt_hyp_1972] at h
  exact h.trans (core_arithmetic_le_lem_4212 K.T_eq K.prop_fld_1224 hc)

theorem sum_eq_zero_lem_62 : AbelianHeightsNs314.E.mvpolyPolyProdDef_8 + AbelianHeightsNs314.E.sumDef_106 = ∑ α, IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α) ∧ AbelianHeightsNs314.E.sumDef_106 = 0 ∧
    AbelianHeightsNs314.E.sumDef_244 = IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α₀) := by
  have hx := ArtinGaloisNs1150.sum_eq_lem_2038 AbelianHeightsNs314.hE
  have hy := ArtinGaloisNs1150.sum_eq_lem_2440 AbelianHeightsNs314.hE
  have hr := ArtinGaloisNs1150.sum_mem_lem_844 AbelianHeightsNs314.hE
  have hy0 : CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)) y = 0 := by
    rw [artin_galois_eq_lem_8786, Function.extend_apply' _ _ _ fun h => I.val_fld_2062 h]
    exact artin_galois_eq_zero_lem_666 sc.n
  have hx0 : CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)) x = IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α₀) := by
    rw [artin_galois_eq_lem_8786, ← I.val_fld_2528, I.matrix_linear_eq_lem_8496.extend_apply]
  have hsum := sum_eq_of_inj_lem_24 sc I.matrix_linear_eq_lem_8496 σ (artinGaloisDef_364 K)
  have h1 := Finset.add_sum_erase Finset.univ (CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ (artinGaloisDef_364 K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have h_witt_hyp_30 : AbelianHeightsNs314.E.sumDef_106 = 0 := by
    simp only [ArtinGaloisNs750.sumDef_106]
    rw [hy, hy0]
  have h_step_hyp_43274 : AbelianHeightsNs314.E.sumDef_244 = IsPrimeSumIntegralNeZeroPred sc.n (artinGaloisDef_364 K α₀) := by
    simp only [ArtinGaloisNs750.sumDef_244]
    rw [hx, hx0]
  refine ⟨?_, h_witt_hyp_30, h_step_hyp_43274⟩
  simp only [ArtinGaloisNs750.mvpolyPolyProdDef_8, ArtinGaloisNs750.sumDef_244, ArtinGaloisNs750.sumDef_106]
  rw [hx, hr, hy, ← hsum]
  linarith

end ArtinGaloisNs2930

namespace ArtinGaloisNs172

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)

theorem artin_galois_le_lem_128 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) ^ 2 ≤ val_fld_3224 ^ 6 := by
  rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, AbelianHeightsNs314.artin_galois_eq_lem_222]
  exact I.tot_deg_le_lem_52

theorem artin_galois_le_lem_2124 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀)) ^ 2 ≤ val_fld_3224 ^ 6 := by
  rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, ArtinGaloisNs2930.artin_galois_eq_lem_1800 AbelianHeightsNs314]
  have h := (abs_le.mp (ArtinGaloisNs2930.abs_sum_le_of_inj_card_lem AbelianHeightsNs314.val_fld_6180 I.matrix_linear_eq_lem_8496 I.deriv_norm_eventually_lem I.card)).2
  have hS := ArtinGaloisNs2930.sum_le_lem_478 (K := K)
  have hs := ArtinGaloisNs2930.small K.prop_fld_1224
  linarith [ArtinGaloisNs2930.artin_galois_le_lem_1944 K.prop_fld_1224]

theorem artin_galois_le_lem_2656 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p AbelianHeightsNs314.u') ^ 2 ≤ val_fld_3224 ^ 6 := by
  rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2]
  have h := (abs_le.mp (ArtinGaloisNs2930.abs_sum_le_of_inj_card_lem AbelianHeightsNs314.val_fld_3182
    (ArtinGaloisNs2930.inj_prop_lem I.matrix_linear_eq_lem_8496 α₀ I.val_fld_2062) I.deriv_norm_eventually_lem I.card)).2
  have hS := ArtinGaloisNs2930.sum_le_lem_478 (K := K)
  have hs := ArtinGaloisNs2930.small K.prop_fld_1224
  have e : AbelianHeightsNs314.u' = AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X := rfl
  rw [e]
  linarith [ArtinGaloisNs2930.artin_galois_le_lem_1944 K.prop_fld_1224]

theorem abs_le_lem_2392 :
    |norm_integral_eq_of_measurable_lem (w.primeDef_126 p AbelianHeightsNs314.u') ^ 2 - norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀)) ^ 2| ≤ val_fld_3224 ^ (-145 : ℤ) := by
  rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, ArtinGaloisNs2930.artin_galois_eq_lem_1800 AbelianHeightsNs314]
  have h1 := abs_le.mp (ArtinGaloisNs2930.abs_sum_le_of_inj_card_lem AbelianHeightsNs314.val_fld_3182
    (ArtinGaloisNs2930.inj_prop_lem I.matrix_linear_eq_lem_8496 α₀ I.val_fld_2062) I.deriv_norm_eventually_lem I.card)
  have h2 := abs_le.mp (ArtinGaloisNs2930.abs_sum_le_of_inj_card_lem AbelianHeightsNs314.val_fld_6180 I.matrix_linear_eq_lem_8496 I.deriv_norm_eventually_lem I.card)
  have hs := ArtinGaloisNs2930.small K.prop_fld_1224
  have e : AbelianHeightsNs314.u' = AbelianHeightsNs314.val_fld_3182.IsConvexMeasureExistsPred2 X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem convex_measure_le_lem_568 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀)) ^ 2 ≤ AbelianHeightsNs314.E.mvpolyPolyProdDef_8 + val_fld_3224 ^ (-145 : ℤ) := by
  rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, ArtinGaloisNs2930.artin_galois_eq_lem_1800 AbelianHeightsNs314]
  have h := (abs_le.mp (ArtinGaloisNs2930.abs_sum_le_of_inj_card_lem AbelianHeightsNs314.val_fld_6180 I.matrix_linear_eq_lem_8496 I.deriv_norm_eventually_lem I.card)).2
  have hm := ArtinGaloisNs2930.sum_eq_zero_lem_62 AbelianHeightsNs314
  have hs := ArtinGaloisNs2930.small K.prop_fld_1224
  linarith [hm.1, hm.2.1]

theorem artin_galois_le_lem_1582 : AbelianHeightsNs314.E.mvpolyPolyProdDef_8 + AbelianHeightsNs314.E.sumDef_106 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (AbelianHeightsNs314.core_arithmetic_le_lem_22 AbelianHeightsNs314.D.c₀)) ^ 2 + val_fld_3224 ^ (-145 : ℤ) := by
  rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p _).2, ArtinGaloisNs2930.artin_galois_eq_lem_1800 AbelianHeightsNs314]
  have h := (abs_le.mp (ArtinGaloisNs2930.abs_sum_le_of_inj_card_lem AbelianHeightsNs314.val_fld_6180 I.matrix_linear_eq_lem_8496 I.deriv_norm_eventually_lem I.card)).1
  have hm := ArtinGaloisNs2930.sum_eq_zero_lem_62 AbelianHeightsNs314
  have hs := ArtinGaloisNs2930.small K.prop_fld_1224
  linarith [hm.1]

theorem artin_galois_le_lem_3700 : tensorLiouvilleDef_126 (w.primeDef_126 p (AbelianHeightsNs314.IsSchemesCurvesNeZeroPred AbelianHeightsNs314.D.c₀)) (AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.MatrixLinearNs2022.X) ≤ AbelianHeightsNs314.D.sumDef_244 + val_fld_3224 ^ (-145 : ℤ) :=
  ArtinGaloisNs2930.artin_galois_le_lem_2662 AbelianHeightsNs314

theorem artin_galois_le_lem_3632 : tensorLiouvilleDef_126 (w.primeDef_126 p AbelianHeightsNs314.u') (AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.Y) ≤ AbelianHeightsNs314.E.sumDef_244 + val_fld_3224 ^ (-145 : ℤ) :=
  ArtinGaloisNs2930.artin_galois_le_lem_2686 AbelianHeightsNs314

theorem artin_galois_le_lem_2500 : AbelianHeightsNs314.E.sumDef_244 ≤ val_fld_3224 := by
  rw [(ArtinGaloisNs2930.sum_eq_zero_lem_62 AbelianHeightsNs314).2.2]
  exact ArtinGaloisNs2930.convex_measure_le_lem_3860 K α₀

theorem artin_galois_le_lem_562 : norm_integral_eq_of_measurable_lem (AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.MatrixLinearNs2022.X) ^ 2 ≤ val_fld_3224 := by
  have hX : MatrixLinearNs1134 (X x) := (convex_measure_iff_lem_316.mp I.deriv_norm_eventually_lem).1 x
  show norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) AbelianHeightsNs314.D.MatrixLinearNs2022.X) ^ 2 ≤ val_fld_3224
  rw [AbelianHeightsNs314.hD.2.2.1, convex_measure_eq_lem_5852 hX.1, hX.H]
  simp only [convexMeasureDef_696, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.val_fld_1412.2.2.2

theorem artin_galois_le_lem_2530 : norm_integral_eq_of_measurable_lem (AbelianHeightsNs314.D.CoreArithmeticNs2796 AbelianHeightsNs314.D.Y) ^ 2 ≤ val_fld_3224 := by
  have hY : MatrixLinearNs1134 (X y) := (convex_measure_iff_lem_316.mp I.deriv_norm_eventually_lem).1 y
  show norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (AbelianHeightsNs314.D.MatrixLinearNs2022.U (.inr ()))) ^ 2 ≤ val_fld_3224
  rw [AbelianHeightsNs314.hD.2.2.2.2.2.1]
  show norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (X y)) ^ 2 ≤ val_fld_3224
  rw [convex_measure_eq_lem_5852 hY.1, hY.H]
  simp only [convexMeasureDef_696, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.val_fld_4378.2.2.2

end ArtinGaloisNs172

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
