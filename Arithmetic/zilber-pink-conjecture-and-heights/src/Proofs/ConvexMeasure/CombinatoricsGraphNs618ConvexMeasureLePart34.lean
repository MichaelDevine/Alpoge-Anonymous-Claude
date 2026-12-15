module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart14
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart92
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMatrix
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart47
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

attribute [-instance] PlacedTensorLiouville.Heights.instFactPrimeValNat_proofs

set_option maxHeartbeats 800000


private theorem convex_measure_le_lem_664 {S p a b q₁ mvpolyPolyMvpolyDef_40 d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_lt_hyp_1364 : 0 < mvpolyPolyMvpolyDef_40)
    (ha : a ≤ p / q₁) (hb : b ≤ p / mvpolyPolyMvpolyDef_40) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_le_hyp_11268 : 4 * p * S ^ 20 ≤ mvpolyPolyMvpolyDef_40)
    (h_step_hyp_62604 : mvpolyPolyMvpolyDef_40 * S ^ 40 ≤ q₁) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * mvpolyPolyMvpolyDef_40 / q₁ ≤ tau_2 S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have h_ne_zero_hyp_1600 : 0 < q₁ := lt_of_lt_of_le (by positivity) h_step_hyp_62604
  have h_eq_hyp_2368 : tau_2 S = 1 / S ^ 20 := by unfold tau_2; rw [inv_pow, one_div]
  have h_le_hyp_14262 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ h_ne_zero_hyp_1600 (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left h_le_hyp_14262 (by positivity)
    linarith
  have h2 : p / mvpolyPolyMvpolyDef_40 ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_lt_hyp_1364 (by positivity)]
    linarith
  have h_eq_hyp_1574 : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * mvpolyPolyMvpolyDef_40 / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_ne_zero_hyp_1600 (by positivity)]
    have h_eq_hyp_9720 : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have linear_recurrence_eq_lem_486 : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have linear_recurrence_eq_lem_500 : mvpolyPolyMvpolyDef_40 * (48 * d * S ^ 20) ≤ mvpolyPolyMvpolyDef_40 * S ^ 40 := by
      rw [h_eq_hyp_9720]; exact mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 h_lt_hyp_1364.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [h_eq_hyp_2368]
  linarith

private theorem log_sum_le_lem_94 {CoreArithmeticNs428 l R artinGaloisDef_1328 : ℝ} {c₀ : ℕ} (hL : 2 ≤ CoreArithmeticNs428) (hl : 2 ≤ l)
    (h_log_le_hyp_950 : Real.log l ≤ CoreArithmeticNs428) (h_step_hyp_14068 : 0 ≤ R) (hR : R ≤ 41 * CoreArithmeticNs428) (hc0 : 0 ≤ artinGaloisDef_1328) (hc : artinGaloisDef_1328 ≤ CoreArithmeticNs428) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * CoreArithmeticNs428 ^ c₀) +
      4 * artinGaloisDef_1328 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * CoreArithmeticNs428 ^ (c₀ + 41) := by
  have h := AnalyticZeroFree.ConvexMeasureNs490.combinatorics_graph_le_lem_2546 (c₀ := c₀) hL hl h_log_le_hyp_950 h_step_hyp_14068 hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * CoreArithmeticNs428 ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_ne_zero_hyp_1368 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have h_step_hyp_61424 : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have val_fld_5668 : 1 ≤ CoreArithmeticNs428 := by linarith
  have e1 : 4 * artinGaloisDef_1328 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * artinGaloisDef_1328 * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * artinGaloisDef_1328 * X ≤ CoreArithmeticNs428 * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * artinGaloisDef_1328 * X) ≤ (l⁻¹.toNNReal : ℝ) * (CoreArithmeticNs428 * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = CoreArithmeticNs428 * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ CoreArithmeticNs428 * (l * CoreArithmeticNs428 ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * CoreArithmeticNs428 ^ (c₀ + 41) := by ring

private theorem det_eq_lem_292 (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨diff_det_eq_of_matrix_lem_6, hap, hH, -, hoff, -⟩ := AnalyticZeroFree.MatrixLinearNs1712.det_coprime_ne_zero_lem
  refine ⟨fun v => ?_, fun v v' h_eq_hyp_9068 => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)) from rfl, ← RingHom.map_det, diff_det_eq_of_matrix_lem_6 v, map_one]
  · have h := hap h_eq_hyp_9068
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v) i j : ℤ) : 𝓞 L) : L) = ((AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred, convexMeasureDef_106] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem CombinatoricsGraphNs232.log_prime_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 l η : ℝ) (q₁ mvpolyPolyMvpolyDef_40 : ℕ)
    [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] (U : ℝ → ℝ≥0) (X : towerBound → convexMeasureDef_696 w.D q₁) (Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → 2 ≤ CoreArithmeticNs428 → Real.log S ≤ CoreArithmeticNs428 → (∀ P ∈ ω.S, Real.log P ≤ CoreArithmeticNs428) →
    CoreArithmeticNs428 ^ c ≤ S → 100 * CoreArithmeticNs428 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ mvpolyPolyMvpolyDef_40) →
    (mvpolyPolyMvpolyDef_40 : ℝ) * S ^ 40 ≤ q₁ → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
        IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P U fun o => e₁ o + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) β (fun _ => q₁) (l * CoreArithmeticNs428 ^ c₀) (200 / S) →
    w.ConvexMeasureNs1088 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
      (Sum.elim (fun _ => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o))
        (fun _ => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 2 * w.artinGaloisDef_1058 β Y o)))
      (l * CoreArithmeticNs428 ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G CoreArithmeticNs428 l η q₁ mvpolyPolyMvpolyDef_40 _ _ U X Y f g hreg prop_fld_2202 hL2 h_log_hyp_372 h_log_le_hyp_12 hLc h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_51772 h_step_hyp_51094 h_lt_hyp_1032 h_le_hyp_12678 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_step_hyp_36616
    hq₁ h_le_hyp_11268 h_step_hyp_63142 hXY h_step_hyp_16730 val_fld_4958 hfg h_mem_hyp_342
  obtain ⟨h_le_hyp_1344, h_step_hyp_57512, h_log_le_hyp_990, h_le_hyp_8320⟩ := id hreg.1
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := CombinatoricsGraphNs232.ConvexMeasureNs2052.artin_galois_le_lem_1856 w hreg
  have h_step_hyp_20084 : (Fintype.card w.D : ℝ) ≤ S := CombinatoricsGraphNs232.ConvexMeasureNs2052.card_le_of_matrix_lem_2 w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_5668 : 1 ≤ CoreArithmeticNs428 := by linarith
  have h_sum_le_hyp_136 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_step_hyp_43654 : CoreArithmeticNs428 ≤ S := by linarith
  have val_fld_1558 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have h_le_hyp_36 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_mem_hyp_2646 : S ≤ l := h_le_hyp_36.trans h_step_hyp_18126
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_log_le_hyp_950 : Real.log l ≤ CoreArithmeticNs428 := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_step_hyp_36616 P₀ hP₀).2]
    exact (Real.log_le_log h_ne_zero_hyp_608 h1).trans (h_log_le_hyp_12 P₀ hP₀)
  have h_log_le_hyp_936 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (h_log_le_hyp_12 P hP).trans h_step_hyp_43654
  have hn3 : ∀ v : Fin 3, convexMeasureDef_106 v ≤ 6 := by
    intro v; fin_cases v <;> simp [convexMeasureDef_106]
  have prop_fld_166 : ∀ P : Nat.Primes, ∃ E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E') ∧
      Indep E' (mvpoly_poly_eq_lem_28 (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o)) E₆) ∧
      card_abs_prod_le_lem (fun o => E₆ o ≠ w.matrix_linear_exists_lem_470 P 1 (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o) o)) +
        card_abs_prod_le_lem (fun o => E' o ≠ w.matrix_linear_exists_lem_470 P 1 (w.artinGaloisDef_1058 β Y o)) + 12 * Fintype.card w.D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ tau_2 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have h_lt_hyp_200 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_le_hyp_4054 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_le_hyp_11598 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have h_le_hyp_6872 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have h_le_hyp_324 : (P : ℕ) ^ 1 ≤ mvpolyPolyMvpolyDef_40 := by
        have h1 := h_le_hyp_11268 P hP
        have h2 : (P : ℝ) ≤ mvpolyPolyMvpolyDef_40 := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.artin_galois_exists_of_prime_zmod_lem hSp β 1
      obtain ⟨h_step_hyp_17142, A', hu, hi, core_arithmetic_eq_lem_23628, h'⟩ := AnalyticZeroFree.Field.zmod_ne_lem_44 (w.matrix_linear_eq_of_mvpoly_poly_lem β) hXY (w.prime_zmod_mem_fld P hSp 1)
        ⟨j, by rw [← w.matrix_eq_lem_658 hSp]; exact hj⟩ h_le_hyp_6872 h_le_hyp_324
      have h_lt_hyp_1364 : (0 : ℝ) < mvpolyPolyMvpolyDef_40 := by
        have : (0 : ℕ) < mvpolyPolyMvpolyDef_40 := Nat.pos_of_ne_zero (NeZero.ne mvpolyPolyMvpolyDef_40)
        exact_mod_cast this
      refine ⟨h_step_hyp_17142, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at core_arithmetic_eq_lem_23628 h'
      simp only [← w.matrix_eq_lem_658 hSp] at core_arithmetic_eq_lem_23628 h'
      exact convex_measure_le_lem_664 h_le_hyp_1344 h_lt_hyp_200 h_lt_hyp_1364 core_arithmetic_eq_lem_23628 h' (hq₁ P hP) (h_le_hyp_11268 P hP) h_step_hyp_63142 (by positivity) h_step_hyp_20084
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using prop_fld_166
  have h_eq_hyp_7104 : ConvexMeasureShapesNs ω S 1 fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U :=
    AnalyticZeroFree.MatrixLinearNs1712.convex_measure_eq_of_measurable_log_lem (γ := fun _ => U) hS1 hS1 h_log_le_hyp_936 fun _ _ => ⟨h_step_hyp_16730, fun μ => by exact_mod_cast val_fld_4958 μ⟩
  have val_fld_5684 : ∀ v : Fin 3, ∃ (y : w.W.M.F) (integralDef_28 : Nat.Primes → ℝ),
      w.IsRat y (20 * √CoreArithmeticNs428 * √(1 + Real.log (√CoreArithmeticNs428 * S)) + 2) (l * CoreArithmeticNs428 ^ c₀) ∧ (∀ P, 0 ≤ integralDef_28 P) ∧
      ∑ P ∈ ω.S, ω.w P * integralDef_28 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ 1),
        w.CombinatoricsGraphNs150 P 1 (tau_2 S) E (fun _ => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => (((convexMeasureDef_106 v : ℕ) : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o)) →
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 (fun (_ : Unit) => convexMeasureDef_644 U) E) ≤ integralDef_28 P := by
    intro v
    have hV := h_mem_hyp_342 (fun _ => w.zmodDef_188 β X fun o => (((convexMeasureDef_106 v : ℕ) : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o)
      (AnalyticZeroFree.MatrixLinearNs1712.witt_subspace_eq_of_zmod_lem_30 (MatrixLinearNs1712.matrix_linear_prop_of_zmod_lem_22 hXY _))
    have ht : w.ArtinGaloisNs2378 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U)
        (fun _ => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => (((convexMeasureDef_106 v : ℕ) : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o)) :=
      MatrixLinearNs1712.convex_measure_prop_of_prime_zmod_lem_66 h_eq_hyp_7104 (fun _ => MatrixLinearNs1712.convex_measure_eq_of_zmod_lem_464 hXY.1 _) fun P hP =>
        ⟨_, MatrixLinearNs1712.zmod_eq_lem_956 hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (convexMeasureDef_106 v) (hn3 v)⟩
    have h_step_hyp_16176 : ∀ P ∈ ω.S, ∀ E : Unit → towerBound → ZMod ((P : ℕ) ^ 1), (MatrixLinearNs1134 fun o α => E α o) →
        norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 ((fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) P) E) ≤ √CoreArithmeticNs428 := by
      intro P hP E h_step_hyp_57612
      have h := w.combinatoricsGraphDef_32.log_card_le_lem_150 P (h_step_hyp_36616 P hP).1 (fun _ => convex_measure_prop_of_measurable_lem_30 h_step_hyp_16730 ⟨1, val_fld_4958⟩) (ϱ := 1)
        (fun _ μ _ => by simp [convexMeasureDef_644, val_fld_4958 μ]) h_step_hyp_57612
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (h_log_le_hyp_12 P hP)
    have hν : 1 ≤ √CoreArithmeticNs428 := Real.one_le_sqrt.mpr val_fld_5668
    have h_step_hyp_31568 : √CoreArithmeticNs428 ≤ S ^ 2 := by
      have h1 : √CoreArithmeticNs428 ≤ CoreArithmeticNs428 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.convex_measure_le_lem_8 hreg ht he hν h_step_hyp_31568 h_step_hyp_16176
  choose y integralDef_28 hyR core_arithmetic_eq_zero_lem_46 hfe hfd using val_fld_5684
  obtain ⟨h_step_hyp_32862, hR'⟩ := AnalyticZeroFree.ConvexMeasureNs490.log_sqrt_le_lem_26 (S := S) hL2 hS1 h_log_hyp_372
  set R' : ℝ := 20 * √CoreArithmeticNs428 * √(1 + Real.log (√CoreArithmeticNs428 * S)) + 2 with h_step_hyp_42748
  have artin_galois_eq_lem_3756 : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * CoreArithmeticNs428 ^ c₀)) := by
    intro v
    have h := IsRat.convex_measure_prop_lem_1232 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ h_ne_zero_hyp_608.le] at h
  obtain ⟨diff_det_eq_of_matrix_lem_6, hap, hH, hoff⟩ := det_eq_lem_292 L
  obtain ⟨-, -, -, hp, -, h_eq_hyp_7622⟩ := AnalyticZeroFree.MatrixLinearNs1712.det_coprime_ne_zero_lem
  have h_abs_ne_zero_hyp_2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_step_hyp_57512
  have h_le_hyp_64 : 100 ≤ G := by linarith
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ G := h_mem_hyp_1054.trans h_abs_ne_zero_hyp_2
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_step_hyp_57512)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_eq_hyp_1320 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have h_lt_hyp_74 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_608.le
    push_cast
    nlinarith
  have h_le_hyp_9404 : CoreArithmeticNs428 ^ c₀ ≤ l := (pow_le_pow_right₀ val_fld_5668 (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans h_mem_hyp_2646)
  have hB : ∑ _v : Fin 3, l * (l * CoreArithmeticNs428 ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * CoreArithmeticNs428 ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_9404 h_ne_zero_hyp_608.le) h_ne_zero_hyp_608.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans h_le_hyp_8320
  obtain ⟨w₀, hw₀, hM⟩ := artin_galois_prop_of_matrix_det_lem_26 w ω h_le_hyp_64 hω polyCoeffSumDef_2 hδ hδ1
    (fun v => (AnalyticZeroFree.MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L)) diff_det_eq_of_matrix_lem_6 hap hH hp hoff (by norm_num) h_eq_hyp_1320 h_eq_hyp_7622
    artin_galois_eq_lem_3756 hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * CoreArithmeticNs428 ^ (c₀ + 41)) := by
    have h := IsRat.convex_measure_prop_lem_1232 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (log_sum_le_lem_94 hL2 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_le_hyp_950 h_step_hyp_32862 hR'
      (by linarith [w.card_lt_lem, w.finrank_card_le_lem_22]) prop_fld_2202)⟩
  have h_step_hyp_52822 := AnalyticZeroFree.ConvexMeasureNs490.convex_measure_le_lem_1306 (l := l) h_le_hyp_1344 h_step_hyp_43654 (by linarith) hR'
  have h_le_hyp_10406 : ∀ τ, tau_2 S ≤ τ → ∀ P ∈ ω.S,
      w.CombinatoricsGraphNs150 P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o))
          (fun (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 2 * w.artinGaloisDef_1058 β Y o))) := by
    intro τ hτ P hP
    have h := (MatrixLinearNs1712.convex_measure_prop_of_prime_zmod_lem_34 hXY (h_step_hyp_36616 P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : ConvexMeasureShapesNs ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using h_log_le_hyp_936 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact convex_measure_prop_of_measurable_lem_30 (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact convex_measure_prop_of_measurable_lem_30 (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, convexMeasureDef_644] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.ArtinGaloisNs2378 ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
      (Sum.elim (fun (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o))
        (fun (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 2 * w.artinGaloisDef_1058 β Y o))) :=
    MatrixLinearNs1712.convex_measure_prop_of_prime_zmod_lem_66 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using MatrixLinearNs1712.convex_measure_eq_of_zmod_lem_464 (β := β) hXY.1 6
      · simpa using MatrixLinearNs1712.convex_measure_eq_of_zmod_lem_464 (β := β) hXY.1 2) fun P hP => ⟨_, h_le_hyp_10406 _ le_rfl P hP⟩
  have h_le_hyp_10768 : tau_2 S ≤ 4 * tau_2 S := by
    have : 0 ≤ tau_2 S := by unfold tau_2; positivity
    linarith
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * ∑ v, integralDef_28 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * integralDef_28 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_step_hyp_47216 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_step_hyp_18126
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ h_ne_zero_hyp_608]
    have h_dvd_hyp_98 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_eq_hyp_32 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P => dist (w.zmodZmodDef P (l⁻¹.toNNReal • w₀))
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 (Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, integralDef_28 v P + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM le_rfl fun P hP hQ => ?_
    have h := ConvexMeasureNs490.convex_measure_prop_of_measurable_prime_lem w (hω hP) (h_step_hyp_36616 P hP).1 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_step_hyp_16730 val_fld_4958 (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => integralDef_28 v P)
      (fun v => hfd v P hP _ (MatrixLinearNs1712.zmod_eq_lem_956 hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (convexMeasureDef_106 v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.convex_measure_prop_of_prime_sum_lem_2 hreg ht hyw h_step_hyp_52822
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => h_le_hyp_10406 _ h_le_hyp_10768 P hP) (g := fun P => ∑ v, integralDef_28 v P)
    (fun P => Finset.sum_nonneg fun v _ => core_arithmetic_eq_zero_lem_46 v P) he IsSumExistsPred28 h_eq_hyp_3334
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end AnalyticZeroFree.Field.Quantitative
