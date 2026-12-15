module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.CoreArithmetic.FieldToF
import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExistsPrime
import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart55
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_log_card_lem_26 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, ConvexMeasureNs1910 n (b i)) (h_step_hyp_1058 : 1 ≤ MatrixLinearNs540)
    (val_fld_3706 : ∀ i m μ, (b i m μ : ℝ) ≤ MatrixLinearNs540) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), convexMeasureDef_462) m μ ≤ b (none, convexMeasureDef_462) m μ ∧
      b (none, convexMeasureDef_462) (m + 1) μ ≤ b (some (.inr j), convexMeasureDef_462) m μ) {k : ℕ} (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≠ 0 → μ ≤ MatrixLinearNs540 ∧
      2 * μ / k ≤ (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ∧
      (b (none, convexMeasureDef_462) m μ : ℝ) - b (some (.inr j), convexMeasureDef_462) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ convexMeasureDef_462 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.ArtinGaloisNs846 ω) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ T)
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n), w.IsPrimeZmodPropPred2 P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : ConvexMeasureNs2026.Data2 w.W.M k) (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v)) (hD : ∀ v, w.height_2 (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n τ E V → dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
        (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {h_step_hyp_34234 : ℝ} {x : w.W.M.F} (hx₀ : x.integrable_integral_eq_of_tendsto_lem = 0) (hxA : w.ConvexMeasureNs14 x R B e)
    (hx : ω.ConvexMeasureNs2124 h_step_hyp_34234 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n τ E' V →
      dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b ∘ Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)) E') ≤ e)
    (hε : h_step_hyp_34234 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) x ≤ 3 * (e₁ + e) + 2 * MatrixLinearNs540 * T / k + 10 := by
  classical
  have h_step_hyp_19462 : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast core_arithmetic_exists_lem_758
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.sum_le_lem_770 (hfin ⟨0, core_arithmetic_exists_lem_758⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have h_step_hyp_14068 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, core_arithmetic_exists_lem_758⟩)
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  have h_step_hyp_61690 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_card_le_hyp_292 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, h_step_hyp_61690, hD1]
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := hD1.trans w.finrank_card_le_lem_22
  have h_card_le_hyp_198 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.finrank_card_le_lem_2]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => coreArithmeticDef_198 (((cN v : ℤ)) : 𝓞 L) with h_ne_zero_hyp_186
  set PolynomialRingsNs748 : ℕ := Finset.univ.sup D.R with h_le_hyp_3060
  have h_le_hyp_12032 : ∀ v, D.R v ≤ PolynomialRingsNs748 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have h_inj_hyp_164 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set matrixMatrixDef_106 : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_step_hyp_54244
  have h_step_hyp_57614 : ∀ v, matrixMatrixDef_106 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_step_hyp_54244, dif_pos hex]
    rw [h_inj_hyp_164 hex.choose_spec]
  have diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1 := by
    intro v
    simp [h_ne_zero_hyp_186, coreArithmeticDef_198, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0 := by
    intro v v' h_eq_hyp_9068
    simp only [h_ne_zero_hyp_186]
    rw [artin_galois_eq_lem_1194]
    intro h
    apply h_eq_hyp_9068
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_le_hyp_10888
  have h_le_hyp_3378 : 1 ≤ Hn := by omega
  have h_abs_hyp_62 : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [h_le_hyp_10888]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((submoduleZmodDef_2 v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (abs_le_lem_2284 (cN v) i i').trans (h_abs_hyp_62 v)
  have h_le_hyp_132 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_3378
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact h_le_hyp_132
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, submoduleZmodDef_2 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + submoduleZmodDef_2 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [h_ne_zero_hyp_186, coreArithmeticDef_198]
  have h_step_hyp_22234 : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [IsMatrixMatrixEqPred14, h_ne_zero_hyp_186, coreArithmeticDef_198, hnd, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_30072 : ∀ v, w.ConvexMeasureReductionNs2 (matrixMatrixDef_106 (nd v)) := fun v => by rw [h_step_hyp_57614]; exact hfin v
  have h_eq_hyp_2580 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (matrixMatrixDef_106 (nd v)) PolynomialRingsNs748 := fun v => by rw [h_step_hyp_57614]; exact (D.int v).mono (h_le_hyp_12032 v)
  obtain ⟨hFf, h_step_hyp_39358, h_eq_hyp_1120, IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_21452, h_step_hyp_38424⟩ := convex_measure_prop_of_matrix_det_lem_10 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap h_le_hyp_3378 hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd h_step_hyp_22234 matrixMatrixDef_106 h_step_hyp_30072 h_eq_hyp_2580 OnePoint.infty (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  have h_finite_hyp_38 := convex_measure_prop_of_matrix_det_lem_18 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap h_le_hyp_3378 hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd h_step_hyp_22234 matrixMatrixDef_106 h_step_hyp_30072 h_eq_hyp_2580 OnePoint.infty (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  set F := coreArithmeticDef_210 nd matrixMatrixDef_106 PolynomialRingsNs748 OnePoint.infty with h_step_hyp_33128
  have h_step_hyp_39576 : D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0) = F := by
    rw [h_step_hyp_33128]
    unfold coreArithmeticDef_210
    rw [convex_measure_eq_lem_220 D (Finset.univ.image nd) matrixMatrixDef_106 PolynomialRingsNs748 nd (by simp)
      (fun v => by rw [convex_measure_eq_of_matrix_lem_70 D (algebraMap (𝓞 L) L) (submoduleZmodDef_2 := submoduleZmodDef_2) (fun v => hg v) v]; exact h_step_hyp_22234 v)
      (fun v => (h_step_hyp_57614 v).symm) h_le_hyp_12032]
    rfl
  rw [h_step_hyp_39576]
  have h_le_hyp_3438 : (PolynomialRingsNs748 : ℝ) ≤ R := by
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, core_arithmetic_exists_lem_758⟩, Finset.mem_univ _⟩ D.R
    have e : (PolynomialRingsNs748 : ℝ) = D.R v := by rw [h_le_hyp_3060, core_arithmetic_eq_lem_15176]
    rw [e]
    exact hR v
  have h_log_le_hyp_1018 : Real.log Hn ≤ T := by
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, core_arithmetic_exists_lem_758⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [h_le_hyp_10888, core_arithmetic_eq_lem_15176]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact diff_on_diff_exists_lem_8 v
  set MatrixLinearNs1282 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with h_mem_hyp_4102
  have h_eq_hyp_8132 : PLift (MatrixLinearNs1282 ^ 10 ≤ ω.Λ) := h_step_hyp_19462
  have h_le_hyp_5574 : (0 : ℝ) ≤ PolynomialRingsNs748 := Nat.cast_nonneg _
  obtain ⟨h_le_hyp_3292, matrixLinearDef_1242, hBS, h_le_hyp_1224, h_le_hyp_2010⟩ : 300 ≤ MatrixLinearNs1282 ∧ (k : ℝ) + T + R + B + 1 ≤ MatrixLinearNs1282 ∧ (k : ℝ) * B ≤ MatrixLinearNs1282 ∧
      (k : ℝ) * PolynomialRingsNs748 ≤ MatrixLinearNs1282 ∧ 2 * R + 1 ≤ MatrixLinearNs1282 := artin_galois_le_lem_3678 (by exact_mod_cast hk) h_step_hyp_14068 hB0 hT h_le_hyp_3438
  clear_value MatrixLinearNs1282
  clear h_mem_hyp_4102
  have h_lt_hyp_2038 : 0 < MatrixLinearNs1282 := lt_of_lt_of_le (by norm_num) h_le_hyp_3292
  have hS1 : (1 : ℝ) ≤ MatrixLinearNs1282 := by linarith only [h_le_hyp_3292]
  have hTS : T ≤ MatrixLinearNs1282 := by linarith only [matrixLinearDef_1242, schemes_curves_mem_lem_272, h_step_hyp_14068, hB0]
  have h_le_hyp_9446 : w.artinGaloisDef_1328 ≤ MatrixLinearNs1282 := prop_fld_2202.trans hTS
  have h_le_hyp_2340 : (Fintype.card w.D : ℝ) ≤ MatrixLinearNs1282 := h_card_le_hyp_292.trans hTS
  have h_sum_hyp_326 : ∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) ≤ k * B := by
    calc ∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_step_hyp_57614]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_norm_lt_hyp_74 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos h_le_hyp_132
  obtain ⟨hL, hL2⟩ := log_le_lem_1040 h_norm_lt_hyp_74 h_le_hyp_14672 h_lt_hyp_2038 h_log_le_hyp_1018 h_le_hyp_3438 matrixLinearDef_1242 hB0 h_le_hyp_1224 schemes_curves_mem_lem_272 h_step_hyp_14068
  have h_eq_hyp_7622 : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * PolynomialRingsNs748) ^ 2 ≤ MatrixLinearNs1282 ^ 2 := pow_le_pow_left₀ (mul_nonneg h_le_hyp_14672.le h_le_hyp_5574) h_le_hyp_1224 2
  have val_fld_3972 : MatrixLinearNs1282 ≤ MatrixLinearNs1282 ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.height_2 F ≤ 4 * MatrixLinearNs1282 ^ 4 := by
    have h1 : w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * PolynomialRingsNs748 + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        MatrixLinearNs1282 * MatrixLinearNs1282 ^ 2 * (2 * MatrixLinearNs1282) := by
      rw [h_eq_hyp_7622, add_zero]
      have h_log_le_hyp_998 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * PolynomialRingsNs748 + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [h_le_hyp_132])
          (by linarith only [mul_nonneg h_le_hyp_14672.le h_le_hyp_5574]))
      have ha : w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 ≤ MatrixLinearNs1282 * MatrixLinearNs1282 ^ 2 :=
        mul_le_mul h_le_hyp_9446 hsq (sq_nonneg _) h_lt_hyp_2038.le
      exact mul_le_mul ha hL2 h_log_le_hyp_998 (by positivity)
    have e : MatrixLinearNs1282 * MatrixLinearNs1282 ^ 2 * (2 * MatrixLinearNs1282) = 2 * MatrixLinearNs1282 ^ 4 := by ring
    have h4 : 0 ≤ MatrixLinearNs1282 ^ 4 := by positivity
    have hF' := h_finite_hyp_38
    linarith only [hF', h_sum_hyp_326, hBS, h1, e, val_fld_3972, h4]
  have h_mem_hyp_942 : mass_2 (w.W.M.Sub Unit) = 1 := by
    rw [ConvexMeasureNs826.sum_mem_lem_2074]
    exact w.W.mass
  have h_step_hyp_12258 : |F.integrable_integral_eq_of_tendsto_lem| ≤ k * PolynomialRingsNs748 := (h_step_hyp_39358.abs_le_lem_2132 h_mem_hyp_942).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_finrank_le_hyp_86 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_hyp_12814 : w.IsRat (κ • F.matrix_linear_eq_lem_3254) (2 * PolynomialRingsNs748) (4 * MatrixLinearNs1282 ^ 4) := by
    have h := (Ext.IsRat.matrix_linear_eq_lem_3254 hFf h_step_hyp_39358).smul κ
    refine h.mono ?_ ?_
    · rw [h_finrank_le_hyp_86, inv_mul_le_iff₀ h_le_hyp_14672]
      linarith only [h_step_hyp_12258]
    · rw [h_finrank_le_hyp_86]
      have h_ne_zero_hyp_1730 : 0 ≤ w.height_2 F := w.sum_le_lem_770 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ schemes_curves_mem_lem_272) h_ne_zero_hyp_1730
      linarith only [this, hDF]
  have h_step_hyp_42424 : w.ConvexMeasureNs14 (κ • F.matrix_linear_eq_lem_3254) (2 * PolynomialRingsNs748) (4 * MatrixLinearNs1282 ^ 4) 0 := ⟨_, h_step_hyp_12814, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * MatrixLinearNs1282) with hK
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by positivity
  have h_eq_hyp_7102 := w.artin_galois_lt_of_card_sum_lem_2 hω IsSumPrimeExistsPred2 h_step_hyp_11650 h_step_hyp_21452 h_ideal_norm_ideal_lt_hyp_12
  have artin_galois_eq_lem_782 : ω.ConvexMeasureNs2124 (1 / 8) fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) < K := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) h_eq_hyp_7102 ?_ (fun P _ h => h)
    refine artin_galois_le_lem_3306 h_le_hyp_3292 h_eq_hyp_8132.down ?_
    have hs0 : 0 ≤ ∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) := Finset.sum_nonneg fun v _ => w.sum_le_lem_770 (h_step_hyp_30072 v)
    have h_ne_zero_hyp_608 : 0 ≤ w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 * Real.log (2 * Hn * k * PolynomialRingsNs748) := by
      rcases Nat.eq_zero_or_pos PolynomialRingsNs748 with h0 | hpos
      · rw [h0]; simp
      · have h_le_hyp_9978 : (1 : ℝ) ≤ PolynomialRingsNs748 := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [h_ne_hyp_148]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [h_le_hyp_132]) schemes_curves_mem_lem_272) h_le_hyp_9978
    have hX : 2 * (k : ℝ) * PolynomialRingsNs748 * (∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 *
        Real.log (2 * Hn * k * PolynomialRingsNs748)) ≤ 2 * MatrixLinearNs1282 * (MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4) :=
      artin_galois_le_lem_160 h_le_hyp_9446 hsq h_lt_hyp_2038 h_ne_hyp_148 hL h_sum_hyp_326 hBS h_le_hyp_1224 hs0 h_ne_zero_hyp_608
    have h_le_hyp_5330 : MatrixLinearNs1282 ^ 3 ≤ MatrixLinearNs1282 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_hyp_61424 : 0 ≤ 2 * (k : ℝ) * PolynomialRingsNs748 * (∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 *
        Real.log (2 * Hn * k * PolynomialRingsNs748)) := by
      have := h_step_hyp_21452 ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * PolynomialRingsNs748 * (∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 *
          Real.log (2 * Hn * k * PolynomialRingsNs748))) ≤ MatrixLinearNs1282 * (2 * MatrixLinearNs1282 * (MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4)) :=
          mul_le_mul h_le_hyp_2340 hX h_step_hyp_61424 h_lt_hyp_2038.le
      _ = 2 * MatrixLinearNs1282 ^ 3 + 2 * MatrixLinearNs1282 ^ 6 := by ring
      _ ≤ 20000 * MatrixLinearNs1282 ^ 6 := by linarith only [h_le_hyp_5330, pow_nonneg h_lt_hyp_2038.le 6]
  have h_eq_hyp_3524 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n), w.IsPrimeZmodPropPred2 P n τ E V →
      dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
        (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => val_fld_5684 v)
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) hx h_eq_hyp_3524) prop_fld_2334) artin_galois_eq_lem_782
  have h_step_hyp_26672 : ω.ConvexMeasureNs2124 (h_step_hyp_34234 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.zmodZmodDef P x) (w.zmodZmodDef P (κ • F.matrix_linear_eq_lem_3254)) ≤ e₁ + e + 2 * MatrixLinearNs540 * T / k + 1 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) core_arithmetic_eq_lem_7230 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_step_hyp_37070⟩, h_step_hyp_54798⟩, h_eq_hyp_7688⟩
    have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h7 := ω.prop_fld_2172 P hP
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    have h_supp_exists_hyp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (prop_fld_2134 P hP)⟩
    have h_step_hyp_36888 : ∀ v, dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
        (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => h_step_hyp_37070 v (Finset.mem_univ v) E hE
    have h_val_lt_hyp_32 : dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b ∘ Equiv.swap (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)) E) ≤ e :=
      hxP E hE
    have h_step_hyp_57612 : MatrixLinearNs1134 fun o i => E i o := by convert hE.1
    have hpr := ArtinGaloisNs420.artin_galois_prop_of_log_prime_lem_2 w P h_step_hyp_36616 h7 hT (hn P hP) j convexMeasureDef_462 h_card_le_hyp_198 b hb h_step_hyp_1058 val_fld_3706
      h_supp_exists_hyp hint hk val_fld_2332 E h_step_hyp_57612 cN h_step_hyp_54798 D.z h_step_hyp_36888 x h_val_lt_hyp_32
    have h_step_hyp_27856 : ∀ a : ℤ, w.ι P h_step_hyp_36616 (a : 𝓞 L) = (a : PrimeZmodPrimeStruct P) := fun a => map_intCast _ a
    have h_inj_hyp_216 : Function.Injective fun v => ((cN v : ℤ) : PrimeZmodPrimeStruct P) := by
      intro a a' h
      apply h_step_hyp_54798
      apply (algebraMap (ZMod P) (PrimeZmodPrimeStruct P)).injective
      simpa [map_intCast] using h
    set matrix_linear_eq_zero_lem_434 : Fin k → OnePoint (PrimeZmodPrimeStruct P) := fun v => (((cN v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with h_step_hyp_410
    have h_inj_hyp_312 : Function.Injective matrix_linear_eq_zero_lem_434 := fun a a' h => h_inj_hyp_216 (OnePoint.coe_injective h)
    set z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = s then w.zmodZmodDef P (D.z h.choose) else 0
      with h_step_hyp_39472
    have h_step_hyp_39330 : ∀ v, z' (matrix_linear_eq_zero_lem_434 v) = w.zmodZmodDef P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = matrix_linear_eq_zero_lem_434 v := ⟨v, rfl⟩
      simp only [h_step_hyp_39472, dif_pos hex]
      rw [h_inj_hyp_312 hex.choose_spec]
    have hz' : ∀ v, z' (matrix_linear_eq_zero_lem_434 v) = w.primeDef_126 (w.convexMeasureDef_482 P h_step_hyp_36616) (matrixMatrixDef_106 (nd v)) := by
      intro v
      rw [h_step_hyp_39330, h_step_hyp_57614, w.artin_galois_eq_of_prime_lem_52 h_step_hyp_36616]
    have h_step_hyp_9322 : Pairwise fun v v' => (w.convexMeasureDef_482 P h_step_hyp_36616).1.ι (submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0) ≠ 0 := by
      intro v v' h_eq_hyp_9068
      show w.ι P h_step_hyp_36616 (submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0) ≠ 0
      simp only [h_ne_zero_hyp_186]
      rw [artin_galois_eq_lem_1194, h_step_hyp_27856]
      intro h
      apply h_eq_hyp_9068
      apply h_inj_hyp_216
      have h2 : ((cN v : ℤ) : PrimeZmodPrimeStruct P) - ((cN v' : ℤ) : PrimeZmodPrimeStruct P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have h_le_hyp_5894 : ∀ v, (w.convexMeasureDef_482 P h_step_hyp_36616).1.ι (submoduleZmodDef_2 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        submoduleZmodDef_2 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P h_step_hyp_36616 (submoduleZmodDef_2 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + submoduleZmodDef_2 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [h_ne_zero_hyp_186, coreArithmeticDef_198]
    have h_step_hyp_28474 : ∀ v, IsMatrixMatrixEqPred14 (w.convexMeasureDef_482 P h_step_hyp_36616).1.ι (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrix_linear_eq_zero_lem_434 v)) = 0 := by
      intro v
      have e0 : submoduleZmodDef_2 v 0 0 = 1 := by simp [h_ne_zero_hyp_186, coreArithmeticDef_198]
      have e1 : submoduleZmodDef_2 v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [h_ne_zero_hyp_186, coreArithmeticDef_198]
      show w.ι P h_step_hyp_36616 (submoduleZmodDef_2 v 0 0) * ((cN v : ℤ) : PrimeZmodPrimeStruct P) + w.ι P h_step_hyp_36616 (submoduleZmodDef_2 v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, h_step_hyp_27856]
      ring
    have h_eq_hyp_2798 : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_step_hyp_36616) F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' PolynomialRingsNs748 OnePoint.infty) ^ 2 ≤
        4 * k * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616) :=
      h_step_hyp_38424 (w.convexMeasureDef_482 P h_step_hyp_36616) h_step_hyp_9322 h_le_hyp_5894 matrix_linear_eq_zero_lem_434 h_step_hyp_28474 z' hz' OnePoint.infty
        (by show (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))).1 * w.ι P h_step_hyp_36616 0 =
          (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))).2 * w.ι P h_step_hyp_36616 1; simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
    have hint' : ∀ s ∈ Finset.univ.image matrix_linear_eq_zero_lem_434, ConvexMeasureNs2026.ConvexMeasureNs836 (z' s) PolynomialRingsNs748 := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [h_step_hyp_39330]
      exact w.artin_galois_eq_lem_8712 h_step_hyp_36616 ((D.int v).mono (h_le_hyp_12032 v))
    have hfz : coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' PolynomialRingsNs748 OnePoint.infty = convexMeasureDef_844 (P : ℕ) (Finset.univ.image matrix_linear_eq_zero_lem_434) z' OnePoint.infty := by
      unfold coreArithmeticDef_210
      rw [← convex_measure_iff_lem_100 (P : ℕ) _ z' _ hint']
    have core_arithmetic_eq_lem_3242 : dist (w.zmodZmodDef P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image matrix_linear_eq_zero_lem_434) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_le_hyp_1224 (h_eq_hyp_7688 h_step_hyp_36616).le (h_step_hyp_11650 (w.convexMeasureDef_482 P h_step_hyp_36616)) h_lt_hyp_2038.le
        have e : MatrixLinearNs1282 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616) = 4 * ((k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616)) := by ring
        linarith only [h1, e, e2]
      have h_le_hyp_13298 := log_le_lem_1322 h_eq_hyp_2798 h4 dist_nonneg
      rw [w.artin_galois_eq_of_prime_lem_52 h_step_hyp_36616, ← hfz]
      exact h_le_hyp_13298
    have h_step_hyp_40928 : dist (w.zmodZmodDef P F) (w.zmodZmodDef P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * MatrixLinearNs540 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add core_arithmetic_eq_lem_3242 hpr)
    have h_step_hyp_37324 : mass_2 ((w.A.res P).M.Sub Unit) = 1 := by simpa using card_lt_lem_30 (ρ := Unit) (w.A.res P).mass
    have h_eq_hyp_498 : ((k : ℝ≥0) • x).matrix_linear_eq_lem_3254 = (k : ℝ≥0) • x := by
      unfold FilteredRingGrading.matrix_linear_eq_lem_3254
      rw [FilteredRingGrading.integral_le_lem_12, hx₀, mul_zero, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
    have hc1 : dist (w.zmodZmodDef P ((k : ℝ≥0) • x)) (w.zmodZmodDef P F).matrix_linear_eq_lem_3254 ≤ 1 + (k * e₁ + 2 * MatrixLinearNs540 * T + k * e) := by
      rw [← h_eq_hyp_498, w.prime_eq_zero_lem_68]
      exact (FilteredRingGrading.abs_le_lem_1176 h_step_hyp_37324 _ _).trans (by rw [dist_comm]; exact h_step_hyp_40928)
    have hxk : w.zmodZmodDef P x = κ • w.zmodZmodDef P ((k : ℝ≥0) • x) := by
      rw [w.matrix_linear_eq_lem_886, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast core_arithmetic_exists_lem_758.ne'), one_smul]
    rw [w.matrix_linear_eq_lem_886, w.prime_eq_zero_lem_68, hxk, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_finrank_le_hyp_86]
    have h_step_hyp_40180 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ schemes_curves_mem_lem_272
    calc (k : ℝ)⁻¹ * dist (w.zmodZmodDef P ((k : ℝ≥0) • x)) (w.zmodZmodDef P F).matrix_linear_eq_lem_3254
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * MatrixLinearNs540 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * MatrixLinearNs540 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * MatrixLinearNs540 * T / k + 1 := by linarith only [h_step_hyp_40180]
  have h_le_hyp_5226 : 0 ≤ h_step_hyp_34234 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) prop_fld_2334
  have h_integrable_hyp_54 : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have h_step_hyp_60538 : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, h_le_hyp_5226, h_integrable_hyp_54]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_step_hyp_60538, hε0, h_le_hyp_14672]
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists (ω := ω) (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩) hlt
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : MatrixLinearNs1282 * K = 1 / 8 := by rw [hK]; field_simp
  have h_card_le_hyp_84 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_le_hyp_6204 : (Fintype.card w.D : ℝ) * (B + 4 * MatrixLinearNs1282 ^ 4 + w.artinGaloisDef_1328 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    artin_galois_le_lem_2788 hK h_le_hyp_3292 h_eq_hyp_8132.down h_le_hyp_9446 matrixLinearDef_1242 schemes_curves_mem_lem_272 h_step_hyp_14068 val_fld_2864 hS1 val_fld_3972 h_card_le_hyp_84 h_le_hyp_2340 h_lt_hyp_2038
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_step_hyp_34234 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * MatrixLinearNs1282 ^ 4 + w.artinGaloisDef_1328 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_le_hyp_6204, hε, h_integrable_hyp_54]
  have h_eq_hyp_3334 := w.sqrt_le_of_card_lem (S := MatrixLinearNs1282) (K := K) (δ := 1 / 4) hxA h_step_hyp_42424 (by norm_num)
    (by linarith only [h_le_hyp_2010, h_step_hyp_14068]) (by linarith only [h_le_hyp_2010, h_le_hyp_3438, h_step_hyp_14068]) h_ideal_norm_ideal_lt_hyp_12 ω hω h_step_hyp_26672 hε'
  have h_step_hyp_57098 : Real.sqrt (8 * MatrixLinearNs1282 * K) = 1 := by
    have e : 8 * MatrixLinearNs1282 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [h_step_hyp_57098] at h_eq_hyp_3334
  rw [dist_comm]
  linarith only [h_eq_hyp_3334, he₁, he0]

end AnalyticZeroFree.Field.Quantitative
