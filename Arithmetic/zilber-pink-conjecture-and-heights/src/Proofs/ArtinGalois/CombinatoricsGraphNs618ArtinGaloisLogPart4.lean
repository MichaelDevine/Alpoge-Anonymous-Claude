module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.CoreArithmetic.FieldToF
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure306
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMatrix
import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart30
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart55
import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_prop_of_log_card_lem_16 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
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
    (u : 𝓞 L) (hu : ∀ v, convexMeasureDef_462 • u ≠ ((cN v : ℤ) : 𝓞 L)) (h_log_hyp_118 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.matrix_linear_exists_lem_470 P 1 (convexMeasureDef_462 • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : ConvexMeasureNs2026.Data2 w.W.M k) (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v)) (hD : ∀ v, w.height_2 (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n τ E V → dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
        (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : towerBound → 𝓞 L} {τ₀ τ' h_step_hyp_34234 : ℝ} (h_step_hyp_53970 : Loc V₀)
    (h_step_hyp_2350 : card_abs_prod_le_lem (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.integrable_integral_eq_of_tendsto_lem = 0) (hxA : w.ConvexMeasureNs14 x R B e)
    (hx : ω.ConvexMeasureNs2124 h_step_hyp_34234 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b E') ≤ e)
    (hε : h_step_hyp_34234 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (((convexMeasureDef_462 • u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254) x ≤ 3 * (e₁ + e) + 2 * MatrixLinearNs540 * T / k + 10 := by
  classical
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast core_arithmetic_exists_lem_758
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.sum_le_lem_770 (hfin ⟨0, core_arithmetic_exists_lem_758⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have h_step_hyp_14068 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, core_arithmetic_exists_lem_758⟩)
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := convexMeasureDef_462 • u with ha
  set submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L) with h_ne_zero_hyp_186
  have h_step_hyp_1538 : ∀ v, submoduleZmodDef_2 v 0 0 = 1 ∧ submoduleZmodDef_2 v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ submoduleZmodDef_2 v 1 0 = 0 ∧ submoduleZmodDef_2 v 1 1 = 1 :=
    fun v => ArtinGaloisNs1234.artin_galois_eq_zero_lem_274 (cN v)
  set PolynomialRingsNs748 : ℕ := Finset.univ.sup D.R with h_le_hyp_3060
  have h_le_hyp_12032 : ∀ v, D.R v ≤ PolynomialRingsNs748 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have h_mem_hyp_2236 : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have h_inj_hyp_164 : Function.Injective nd := fun v v' h => h_mem_hyp_2236 (OnePoint.coe_injective h)
  set matrixMatrixDef_106 : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_step_hyp_54244
  have h_step_hyp_57614 : ∀ v, matrixMatrixDef_106 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_step_hyp_54244, dif_pos hex]
    rw [h_inj_hyp_164 hex.choose_spec]
  have h_step_hyp_39576 : D.matrixLinearDef_38.convex_measure_eq_lem_120 (((a : 𝓞 L) : L), 1) = coreArithmeticDef_210 nd matrixMatrixDef_106 PolynomialRingsNs748 (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold coreArithmeticDef_210
    rw [convex_measure_eq_lem_220 D (Finset.univ.image nd) matrixMatrixDef_106 PolynomialRingsNs748 nd (by simp) (fun v => by
      simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, toF, coreArithmeticDef_198, hnd, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]) (fun v => (h_step_hyp_57614 v).symm) h_le_hyp_12032]
    rfl
  have diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (h_step_hyp_1538 v).1, (h_step_hyp_1538 v).2.1, (h_step_hyp_1538 v).2.2.1, (h_step_hyp_1538 v).2.2.2]
    ring
  have hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0 := by
    intro v v' h_eq_hyp_9068 h
    rw [(h_step_hyp_1538 v).1, (h_step_hyp_1538 v').2.1, (h_step_hyp_1538 v).2.1, (h_step_hyp_1538 v').1] at h
    apply h_eq_hyp_9068
    apply h_mem_hyp_2236
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_ne_zero_hyp_124
  set MatrixLinearNs2250 : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with h_le_hyp_12138
  set Hn : ℕ := Hc * MatrixLinearNs2250 with h_step_hyp_27078
  have h_val_hyp_162 : 1 ≤ Hc := by omega
  have h_val_hyp_174 : 1 ≤ MatrixLinearNs2250 := by omega
  have h_le_hyp_3378 : 1 ≤ Hn := one_le_mul h_val_hyp_162 h_val_hyp_174
  have h_le_hyp_2844 : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc h_val_hyp_174
  have h_le_hyp_10982 : (MatrixLinearNs2250 : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left MatrixLinearNs2250 h_val_hyp_162
  have hH : ∀ v i l, NumberField.house ((submoduleZmodDef_2 v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := ArtinGaloisNs1234.artin_galois_le_lem_2856 (L := L) (cN v) i l
    change NumberField.house ((coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, ArtinGaloisNs1234.artin_galois_eq_lem_3860]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [h_ne_zero_hyp_124]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) h_le_hyp_2844
  have h_step_hyp_7924 : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ h_le_hyp_10982
    rw [h_le_hyp_12138]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast h_le_hyp_3378
  have hoff : ∀ v, submoduleZmodDef_2 v 0 0 * a + submoduleZmodDef_2 v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(h_step_hyp_1538 v).1, (h_step_hyp_1538 v).2.1] at h
    exact hu v (by linear_combination h)
  have h_step_hyp_22234 : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [IsMatrixMatrixEqPred14, (h_step_hyp_1538 v).1, (h_step_hyp_1538 v).2.1, hnd, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_30072 : ∀ v, w.ConvexMeasureReductionNs2 (matrixMatrixDef_106 (nd v)) := fun v => by rw [h_step_hyp_57614]; exact hfin v
  have h_eq_hyp_2580 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (matrixMatrixDef_106 (nd v)) PolynomialRingsNs748 := fun v => by rw [h_step_hyp_57614]; exact (D.int v).mono (h_le_hyp_12032 v)
  obtain ⟨hFf, h_step_hyp_39358, h_eq_hyp_1120, IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_21452, h_step_hyp_38424⟩ := convex_measure_prop_of_matrix_det_lem_10 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap h_le_hyp_3378 hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd h_step_hyp_22234 matrixMatrixDef_106 h_step_hyp_30072 h_eq_hyp_2580 (((a : 𝓞 L) : L) : OnePoint L) (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  have h_finite_hyp_38 := artin_galois_prop_of_matrix_det_lem_22 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap h_le_hyp_3378 hH a (fun v => by simpa using hoff v) nd h_step_hyp_22234 matrixMatrixDef_106 h_step_hyp_30072
    h_eq_hyp_2580 (((a : 𝓞 L) : L) : OnePoint L) (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  set F := coreArithmeticDef_210 nd matrixMatrixDef_106 PolynomialRingsNs748 (((a : 𝓞 L) : L) : OnePoint L) with h_step_hyp_33128
  rw [h_step_hyp_39576]
  have h_le_hyp_3438 : (PolynomialRingsNs748 : ℝ) ≤ R := by
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, core_arithmetic_exists_lem_758⟩, Finset.mem_univ _⟩ D.R
    have e : (PolynomialRingsNs748 : ℝ) = D.R v := by rw [h_le_hyp_3060, core_arithmetic_eq_lem_15176]
    rw [e]
    exact hR v
  have h_log_le_hyp_742 : Real.log Hc ≤ T := ArtinGaloisNs1234.log_le_of_abs_lem core_arithmetic_exists_lem_758 cN diff_on_diff_exists_lem_8
  have h_log_height_hyp_38 : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := ArtinGaloisNs158.artin_galois_eq_lem_9250 convexMeasureDef_462 u
  have h_log_le_hyp_164 : Real.log MatrixLinearNs2250 ≤ T + 1 := ArtinGaloisNs1234.log_le_lem_1424 h_step_hyp_7924 (by rw [h_log_height_hyp_38]; exact h_log_hyp_118)
  have h_le_hyp_8412 : (0 : ℝ) < Hc := by exact_mod_cast h_val_hyp_162
  have h_lt_hyp_266 : (0 : ℝ) < MatrixLinearNs2250 := by exact_mod_cast h_val_hyp_174
  have h_log_le_hyp_1018 : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * MatrixLinearNs2250 := by rw [h_step_hyp_27078]; push_cast; ring
    rw [e, Real.log_mul h_le_hyp_8412.ne' h_lt_hyp_266.ne']
    linarith only [h_log_le_hyp_742, h_log_le_hyp_164]
  have h_le_hyp_132 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_3378
  have h_norm_lt_hyp_74 : (0 : ℝ) < Hn := by linarith only [h_le_hyp_132]
  obtain ⟨MatrixLinearNs1282, h_mem_hyp_4102⟩ : ∃ MatrixLinearNs1282 : ℝ, MatrixLinearNs1282 = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have h_eq_hyp_8132 : MatrixLinearNs1282 ^ 10 ≤ ω.Λ := by rw [h_mem_hyp_4102]; exact hΛ
  have h_eq_zero_hyp_36 : (PolynomialRingsNs748 : ℝ) = 0 ∨ 1 ≤ (PolynomialRingsNs748 : ℝ) := by
    rcases Nat.eq_zero_or_pos PolynomialRingsNs748 with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have h_step_hyp_51478 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have h_card_le_hyp_84 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨h_le_hyp_3292, h_step_hyp_45154, h_step_hyp_48044, h_le_hyp_8002, h_le_hyp_9446, hRS, h_le_hyp_2340, hL, h_le_hyp_7344, hL2, h_le_hyp_11852⟩ :=
    ArtinGaloisNs1234.core_arithmetic_le_lem_104 (by exact_mod_cast hk) h_eq_zero_hyp_36 h_le_hyp_3438 hB0 hT prop_fld_2202 h_card_le_hyp_84 h_step_hyp_51478 hcard h_le_hyp_132 h_log_le_hyp_1018 h_step_hyp_7924 hp₁ h_mem_hyp_4102
  have h_lt_hyp_2038 : 0 < MatrixLinearNs1282 := by linarith only [h_le_hyp_3292]
  have h_sum_hyp_326 : ∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) ≤ k * B := by
    calc ∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_step_hyp_57614]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_le_hyp_5574 : (0 : ℝ) ≤ PolynomialRingsNs748 := Nat.cast_nonneg _
  have h_le_hyp_4670 : (0 : ℝ) ≤ k * PolynomialRingsNs748 := mul_nonneg h_le_hyp_14672.le h_le_hyp_5574
  have val_fld_1558 : MatrixLinearNs1282 ≤ MatrixLinearNs1282 ^ 4 := le_self_pow₀ (by linarith only [h_le_hyp_3292]) (by norm_num)
  have hDF : w.height_2 F ≤ 2 * MatrixLinearNs1282 ^ 4 := by
    have h := ArtinGaloisNs1234.polynomial_rings_le_lem_1534 h_le_hyp_9446 h_le_hyp_4670 h_step_hyp_45154 h_le_hyp_11852 hL2
    linarith only [h_finite_hyp_38, h_sum_hyp_326, h, h_step_hyp_48044, val_fld_1558]
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 _
  have h_step_hyp_12258 : |F.integrable_integral_eq_of_tendsto_lem| ≤ k * PolynomialRingsNs748 := (h_step_hyp_39358.abs_le_lem_2132 hm).2
  have h_le_hyp_8884 : 0 ≤ w.height_2 F := w.sum_le_lem_770 hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_finrank_le_hyp_86 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_hyp_2576 : (κ : ℝ) ≤ 1 := by rw [h_finrank_le_hyp_86]; exact inv_le_one_of_one_le₀ schemes_curves_mem_lem_272
  have h_step_hyp_12814 : w.IsRat (κ • F.matrix_linear_eq_lem_3254) (2 * PolynomialRingsNs748) (2 * MatrixLinearNs1282 ^ 4) := by
    refine ((Ext.IsRat.matrix_linear_eq_lem_3254 hFf h_step_hyp_39358).smul κ).mono ?_ ?_
    · rw [h_finrank_le_hyp_86, inv_mul_le_iff₀ h_le_hyp_14672]
      linarith only [h_step_hyp_12258]
    · have := mul_le_mul_of_nonneg_right h_le_hyp_2576 h_le_hyp_8884
      linarith only [this, hDF]
  have h_step_hyp_42424 : w.ConvexMeasureNs14 (κ • F.matrix_linear_eq_lem_3254) (2 * PolynomialRingsNs748) (2 * MatrixLinearNs1282 ^ 4) 0 := ⟨_, h_step_hyp_12814, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * MatrixLinearNs1282) := ⟨_, rfl⟩
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by rw [hK]; positivity
  have hSK : MatrixLinearNs1282 * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩ : ∃ matrixDetMatrixDef_18 : ℝ, matrixDetMatrixDef_18 = 2 * MatrixLinearNs1282 * (MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4) := ⟨_, rfl⟩
  have h_step_hyp_44180 : ∀ T' : Finset (CoreArithmeticNs226 L), ∑ q ∈ T', IsSumPrimeExistsPred2 q * w.galoisLogCardDef q ≤ matrixDetMatrixDef_18 := by
    intro T'
    refine (h_step_hyp_21452 T').trans ?_
    have h1 := ArtinGaloisNs1234.polynomial_rings_le_lem_1534 h_le_hyp_9446 h_le_hyp_4670 h_step_hyp_45154 h_le_hyp_7344 hL
    have h2 : ∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 * Real.log (2 * Hn * k * PolynomialRingsNs748) ≤
        MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4 := by linarith only [h1, h_sum_hyp_326, h_step_hyp_48044]
    have h3 : 2 * (k : ℝ) * PolynomialRingsNs748 ≤ 2 * MatrixLinearNs1282 := by linarith only [h_step_hyp_45154]
    rw [h_step_hyp_18248]
    calc 2 * (k : ℝ) * PolynomialRingsNs748 * (∑ v, w.height_2 (matrixMatrixDef_106 (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * PolynomialRingsNs748) ^ 2 * Real.log (2 * Hn * k * PolynomialRingsNs748))
        ≤ 2 * (k : ℝ) * PolynomialRingsNs748 * (MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * MatrixLinearNs1282 * (MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_norm_le_hyp_38 : ∀ i : ℕ, i ≤ 6 → MatrixLinearNs1282 ^ i ≤ MatrixLinearNs1282 ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [h_le_hyp_3292]) hi
  have h_eq_hyp_7102 := w.artin_galois_lt_of_card_sum_lem_2 hω IsSumPrimeExistsPred2 h_step_hyp_11650 h_step_hyp_44180 h_ideal_norm_ideal_lt_hyp_12
  have artin_galois_eq_lem_782 : ω.ConvexMeasureNs2124 (1 / 8) fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) < K := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) h_eq_hyp_7102 ?_ (fun P _ h => h)
    rw [hK]
    refine ArtinGaloisNs1234.convex_measure_prop_of_matrix_sum_lem h_le_hyp_3292 h_eq_hyp_8132 ?_
    have h1 : (Fintype.card w.D : ℝ) * matrixDetMatrixDef_18 ≤ MatrixLinearNs1282 * matrixDetMatrixDef_18 := mul_le_mul_of_nonneg_right h_le_hyp_2340 (by rw [h_step_hyp_18248]; positivity)
    have e : MatrixLinearNs1282 * (2 * MatrixLinearNs1282 * (MatrixLinearNs1282 + MatrixLinearNs1282 ^ 4)) = 2 * MatrixLinearNs1282 ^ 3 + 2 * MatrixLinearNs1282 ^ 6 := by ring
    rw [h_step_hyp_18248] at h1 ⊢
    linarith only [h1, e, h_norm_le_hyp_38 3 (by norm_num), pow_nonneg h_lt_hyp_2038.le 6]
  have h_eq_hyp_3524 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n), w.IsPrimeZmodPropPred2 P n τ E V →
      dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => val_fld_5684 v)
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) hx h_eq_hyp_3524) prop_fld_2334) artin_galois_eq_lem_782
  have h_mem_hyp_2698 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.finrank_card_le_lem_2]
    push_cast
    linarith only [hcard]
  have h_step_hyp_26672 : ω.ConvexMeasureNs2124 (h_step_hyp_34234 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.zmodZmodDef P x) (w.zmodZmodDef P (κ • F.matrix_linear_eq_lem_3254)) ≤ e₁ + e + 2 * MatrixLinearNs540 * T / k + 1 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) core_arithmetic_eq_lem_7230 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_step_hyp_37070⟩, h_step_hyp_54798⟩, h_eq_hyp_7688⟩
    have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h7 := ω.prop_fld_2172 P hP
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    obtain ⟨E', h_step_hyp_44880, h_step_hyp_25598⟩ := ArtinGaloisNs1234.artin_galois_prop_of_prime_zmod_lem_16 w P h_step_hyp_36616 h7 j convexMeasureDef_462 b hb heq V E hE u h_step_hyp_2350 hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := ArtinGaloisNs1234.mvpoly_poly_eq_lem_30 w h_step_hyp_36616 n a
    have h_inj_hyp_216 : Function.Injective fun v => ((cN v : ℤ) : PrimeZmodPrimeStruct P) := by
      intro v v' h
      apply h_step_hyp_54798.1
      apply (algebraMap (ZMod P) (PrimeZmodPrimeStruct P)).injective
      simpa [map_intCast] using h
    set matrix_linear_eq_zero_lem_434 : Fin k → OnePoint (PrimeZmodPrimeStruct P) := fun v => (((cN v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with h_step_hyp_410
    have h_inj_hyp_312 : Function.Injective matrix_linear_eq_zero_lem_434 := fun v v' h => h_inj_hyp_216 (OnePoint.coe_injective h)
    set z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, matrix_linear_eq_zero_lem_434 v = t then w.zmodZmodDef P (D.z h.choose) else 0 with h_step_hyp_39472
    have h_step_hyp_31188 : ∀ v, z' (matrix_linear_eq_zero_lem_434 v) = w.zmodZmodDef P (D.z v) := by
      intro v
      have hex : ∃ v', matrix_linear_eq_zero_lem_434 v' = matrix_linear_eq_zero_lem_434 v := ⟨v, rfl⟩
      simp only [h_step_hyp_39472, dif_pos hex]
      rw [h_inj_hyp_312 hex.choose_spec]
    have hz' : ∀ v, z' (matrix_linear_eq_zero_lem_434 v) = w.primeDef_126 (w.convexMeasureDef_482 P h_step_hyp_36616) (matrixMatrixDef_106 (nd v)) := by
      intro v
      rw [h_step_hyp_31188, h_step_hyp_57614, w.artin_galois_eq_of_prime_lem_52 h_step_hyp_36616]
    have h_step_hyp_9322 : Pairwise fun v v' => (w.convexMeasureDef_482 P h_step_hyp_36616).1.ι (submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0) ≠ 0 := by
      intro v v' h_eq_hyp_9068 h
      have e : submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(h_step_hyp_1538 v).1, (h_step_hyp_1538 v').2.1, (h_step_hyp_1538 v).2.1, (h_step_hyp_1538 v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply h_eq_hyp_9068
      apply h_inj_hyp_216
      have h' : ((cN v : ℤ) : PrimeZmodPrimeStruct P) - ((cN v' : ℤ) : PrimeZmodPrimeStruct P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have h_le_hyp_5894 : ∀ v, (w.convexMeasureDef_482 P h_step_hyp_36616).1.ι (submoduleZmodDef_2 v 0 0 * (a, (1 : 𝓞 L)).1 + submoduleZmodDef_2 v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : submoduleZmodDef_2 v 0 0 * (a, (1 : 𝓞 L)).1 + submoduleZmodDef_2 v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(h_step_hyp_1538 v).1, (h_step_hyp_1538 v).2.1]
        ring
      rw [e] at h
      have h0 : w.matrix_linear_exists_lem_470 P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.artin_galois_iff_lem_18 h_step_hyp_36616 _).1 h
      rw [map_sub, w.zmod_eq_lem_88 h_step_hyp_36616] at h0
      exact h_step_hyp_54798.2 v (sub_eq_zero.1 h0)
    have h_step_hyp_28474 : ∀ v, IsMatrixMatrixEqPred14 (w.convexMeasureDef_482 P h_step_hyp_36616).1.ι (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrix_linear_eq_zero_lem_434 v)) = 0 := by
      intro v
      exact ArtinGaloisNs1234.artin_galois_eq_zero_lem_54 _ (cN v)
    have hs' : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((((s : ℤ) : PrimeZmodPrimeStruct P)) : OnePoint (PrimeZmodPrimeStruct P))).1 * w.ι P h_step_hyp_36616 (a, (1 : 𝓞 L)).2 =
        (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((((s : ℤ) : PrimeZmodPrimeStruct P)) : OnePoint (PrimeZmodPrimeStruct P))).2 * w.ι P h_step_hyp_36616 (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : PrimeZmodPrimeStruct P) * w.ι P h_step_hyp_36616 1 = 1 * w.ι P h_step_hyp_36616 a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have h_norm_lt_hyp_26 := h_step_hyp_38424 (w.convexMeasureDef_482 P h_step_hyp_36616) h_step_hyp_9322 h_le_hyp_5894 matrix_linear_eq_zero_lem_434 h_step_hyp_28474 z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image matrix_linear_eq_zero_lem_434, ConvexMeasureNs2026.ConvexMeasureNs836 (z' t) PolynomialRingsNs748 := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [h_step_hyp_31188]
      exact w.artin_galois_eq_lem_8712 h_step_hyp_36616 ((D.int v).mono (h_le_hyp_12032 v))
    have hfz : coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' PolynomialRingsNs748 ((((s : ℤ) : PrimeZmodPrimeStruct P)) : OnePoint (PrimeZmodPrimeStruct P)) =
        IsConvexMeasureExistsPred82 (P : ℕ) cN (fun v => w.zmodZmodDef P (D.z v)) s := by
      unfold coreArithmeticDef_210
      rw [← convex_measure_iff_lem_100 (P : ℕ) _ z' _ hint']
      unfold IsConvexMeasureExistsPred82
      rfl
    have h_step_hyp_50708 : dist (w.zmodZmodDef P F) (IsConvexMeasureExistsPred82 (P : ℕ) cN (fun v => w.zmodZmodDef P (D.z v)) s) ^ 2 ≤
        4 * k * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616) := by
      rw [w.artin_galois_eq_of_prime_lem_52 h_step_hyp_36616, ← hfz]
      exact h_norm_lt_hyp_26
    have hxs : dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← h_step_hyp_25598]
      exact hxP E' h_step_hyp_44880
    have hpr := artin_galois_prop_of_log_prime_lem_4 w P h_step_hyp_36616 h7 hT (hn P hP) j convexMeasureDef_462 h_mem_hyp_2698 b hb h_step_hyp_1058 val_fld_3706
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (prop_fld_2134 P hP)⟩) hint hk val_fld_2332
      E (by convert hE.1) cN h_step_hyp_54798.1 (fun v => D.z v) (fun v => h_step_hyp_37070 v (Finset.mem_univ v) E hE) s x hxs
    have core_arithmetic_eq_lem_3242 : dist (w.zmodZmodDef P F) (IsConvexMeasureExistsPred82 (P : ℕ) cN (fun v => w.zmodZmodDef P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_step_hyp_45154 (h_eq_hyp_7688 h_step_hyp_36616).le (h_step_hyp_11650 _) h_lt_hyp_2038.le
        have e2 : 4 * (k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616) = 4 * ((k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P h_step_hyp_36616)) := by ring
        linarith only [h1, hSK, e2]
      exact ArtinGaloisNs1234.log_card_le_lem_90 h_step_hyp_50708 h4 dist_nonneg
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
  have h_step_hyp_60538 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_le_hyp_5226, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_step_hyp_60538, hε0, h_le_hyp_14672]
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists (ω := ω) (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩) hlt
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_le_hyp_6204 : (Fintype.card w.D : ℝ) * (B + 2 * MatrixLinearNs1282 ^ 4 + w.artinGaloisDef_1328 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine ArtinGaloisNs1234.convex_measure_prop_of_matrix_sum_lem h_le_hyp_3292 h_eq_hyp_8132 ?_
    have e : w.artinGaloisDef_1328 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4)) = w.artinGaloisDef_1328 * (8 * MatrixLinearNs1282 ^ 2) := by field_simp; ring
    have h_dvd_hyp_98 : w.artinGaloisDef_1328 * (8 * MatrixLinearNs1282 ^ 2) ≤ MatrixLinearNs1282 * (8 * MatrixLinearNs1282 ^ 2) := mul_le_mul_of_nonneg_right h_le_hyp_9446 (by positivity)
    have core_arithmetic_prop_lem_2620 : B + 2 * MatrixLinearNs1282 ^ 4 + w.artinGaloisDef_1328 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4)) ≤ 11 * MatrixLinearNs1282 ^ 4 := by
      have matrix_linear_eq_lem_9940 : MatrixLinearNs1282 * (8 * MatrixLinearNs1282 ^ 2) = 8 * MatrixLinearNs1282 ^ 3 := by ring
      have complex_analytic_lt_lem_12 : MatrixLinearNs1282 ^ 3 ≤ MatrixLinearNs1282 ^ 4 := pow_le_pow_right₀ (by linarith only [h_le_hyp_3292]) (by norm_num)
      linarith only [e, h_dvd_hyp_98, matrix_linear_eq_lem_9940, complex_analytic_lt_lem_12, h_le_hyp_8002, val_fld_1558]
    have h1 := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_card_le_hyp_84
    have h2 : (Fintype.card w.D : ℝ) * (11 * MatrixLinearNs1282 ^ 4) ≤ MatrixLinearNs1282 * (11 * MatrixLinearNs1282 ^ 4) :=
      mul_le_mul_of_nonneg_right h_le_hyp_2340 (by positivity)
    have matrix_linear_eq_lem_8308 : MatrixLinearNs1282 * (11 * MatrixLinearNs1282 ^ 4) = 11 * MatrixLinearNs1282 ^ 5 := by ring
    linarith only [h1, h2, matrix_linear_eq_lem_8308, h_norm_le_hyp_38 5 (by norm_num), pow_nonneg h_lt_hyp_2038.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_step_hyp_34234 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * MatrixLinearNs1282 ^ 4 + w.artinGaloisDef_1328 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_le_hyp_6204, h_step_hyp_60538, hε]
  have hfin := w.sqrt_le_of_card_lem (S := MatrixLinearNs1282) (K := K) (δ := 1 / 4) hxA h_step_hyp_42424 (by norm_num)
    (by linarith only [hRS, h_step_hyp_14068]) (by linarith only [hRS, h_le_hyp_3438]) h_ideal_norm_ideal_lt_hyp_12 ω hω h_step_hyp_26672 hε'
  have h_step_hyp_57098 : Real.sqrt (8 * MatrixLinearNs1282 * K) = 1 := by
    have e : 8 * MatrixLinearNs1282 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [h_step_hyp_57098] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end AnalyticZeroFree.Field.Quantitative
