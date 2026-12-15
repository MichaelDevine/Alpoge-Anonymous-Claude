module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsExists114
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MatrixMatrix212
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrix212
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_prop_of_matrix_det_lem_20 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.ArtinGaloisNs846 ω)
    (hc : w.artinGaloisDef_1328 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {Hn : ℕ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) (diff_on_diff_exists_lem_8 : Real.log Hn ≤ S)
    (hoff : ∀ v, submoduleZmodDef_2 v 0 1 ≠ 0) {u : w.W.M.F} (matrixLinearDef_580 : w.ConvexMeasureReductionNs2 u) {h_step_hyp_17918 : ℝ} (hu : ConvexMeasureExactNs u h_step_hyp_17918) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (h_le_hyp_2296 : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (h_step_hyp_42640 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.artinGaloisDef_1328 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.artinGaloisDef_1328 * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.ConvexMeasureNs2124 δ fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
        (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) → ∀ s : OnePoint (PrimeZmodPrimeStruct P),
        s ∉ Set.range nd → (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 = 0 → ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
          dist (w.zmodZmodDef P x) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_mem_hyp_942 : mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
  have h_step_hyp_14068 : 0 ≤ R := CoreArithmeticNs1702.core_arithmetic_le_lem_1932 h_mem_hyp_942 (hy ⟨0, hk⟩).range
  have h_le_hyp_12676 : 0 ≤ h_step_hyp_17918 := CoreArithmeticNs1702.core_arithmetic_le_lem_1932 h_mem_hyp_942 hu
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have h_step_hyp_20084 : (Fintype.card w.D : ℝ) ≤ S := w.finrank_card_le_lem_22.trans hc
  set R' : ℕ := ⌈R⌉₊ + 2 with h_step_hyp_42748
  have h_le_hyp_7244 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [h_step_hyp_42748]
    push_cast
    linarith
  have h_le_hyp_8144 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one h_step_hyp_14068
    rw [h_step_hyp_42748]
    push_cast
    linarith
  choose z h_step_hyp_51068 h_step_hyp_62768 h_step_hyp_12788 h_step_hyp_59648 h_step_hyp_19340 h_step_hyp_25284 using
    fun v => abs_exists_lem_114 w (hy v) one_pos h_le_hyp_7244
  simp only [mul_one] at h_step_hyp_59648 h_step_hyp_19340 h_step_hyp_25284
  unfold ConvexMeasureLatNs at h_step_hyp_25284
  have hzint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R' := fun v => CoreArithmeticNs1702.core_arithmetic_prop_lem_3780 (h_step_hyp_62768 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => ArtinGaloisNs2886.matrixMatrixDef_212 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) with h_step_hyp_25986
  have hnd : ∀ v, IsMatrixMatrixEqPred14 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := fun v =>
    ArtinGaloisNs2886.artin_galois_eq_zero_of_matrix_lem_4 _ (submoduleZmodDef_2 v)
  have h_inj_hyp_250 : Function.Injective nd := ArtinGaloisNs2886.inj_eq_of_matrix_lem_2 hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : ∀ v, Z (nd v) = z v := fun v => by simp only [h_step_hyp_32496, Function.leftInverse_invFun h_inj_hyp_250 v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with h_step_hyp_57274
  have h_step_hyp_57108 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s₀ = (0, 1) := rfl
  have h_step_hyp_48600 : ∀ v, submoduleZmodDef_2 v 0 0 * (0, 1).1 + submoduleZmodDef_2 v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_10888
  have infPlaceFinPlaceDiscrDef : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have h_step_hyp_26740 : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast h_le_hyp_10888
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨h_step_hyp_35148, h_step_hyp_22030, h_step_hyp_12258, IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_33420, h_step_hyp_48086⟩ :=
    convex_measure_prop_of_matrix_det_lem_10 w (p := (0, 1)) submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap h_le_hyp_10888 hH hcop infPlaceFinPlaceDiscrDef h_step_hyp_26740 h_step_hyp_48600 nd hnd Z
      (fun v => by rw [IsConvexMeasureExistsPred82]; exact h_step_hyp_51068 v) (fun v => by rw [IsConvexMeasureExistsPred82]; exact hzint v) s₀ (by simp [h_step_hyp_57108])
  set F := coreArithmeticDef_210 nd Z R' s₀ with h_step_hyp_33128
  let E : w.ArtinGaloisNs1830 k :=
    { matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap z R' hzint with
      submoduleZmodDef_2 := submoduleZmodDef_2
      cast := fun _ => rfl
      one := diff_det_eq_of_matrix_lem_6
      fin := h_step_hyp_51068
      H := Hn
      one_le := h_le_hyp_10888
      bound := hH }
  have zmodZmodDef_144 : E.MatrixLinearNs2764 (0, 1) := by
    have h := convex_measure_prop_of_matrix_det_lem_2 w diff_det_eq_of_matrix_lem_6 hap hcop h_step_hyp_48600 z R' hzint
    simpa using h
  have hFE : F = E.convex_measure_eq_lem_120 (0, 1) := by
    have h := convex_measure_prop_of_matrix_det_lem w diff_det_eq_of_matrix_lem_6 hap hcop h_step_hyp_48600 (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [IsConvexMeasureExistsPred82]; exact hzint v) (s := s₀) (by simp [h_step_hyp_57108])
    rw [h_step_hyp_33128]
    unfold coreArithmeticDef_210
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y₁ v) R'), y₁ = z →
        (matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y₁ R' h₁).convex_measure_eq_lem_120 (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.convex_measure_eq_lem_120 (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext IsConvexMeasureExistsPred82)
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with h_step_hyp_34364
  have h_eq_hyp_8184 : (t' : ℝ) = t := rfl
  have h_ne_zero_hyp_1562 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [h_eq_hyp_8184, NNReal.coe_zero] at this
    linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  set h_step_hyp_38022 : ℕ := ⌈t * ρ₀⌉₊ + 2 with h_step_hyp_26232
  have h_le_hyp_1142 : t * ρ₀ + 2 ≤ (h_step_hyp_38022 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [h_step_hyp_26232]
    push_cast
    linarith
  have h_le_hyp_1106 : (h_step_hyp_38022 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [h_step_hyp_26232]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht h_le_hyp_2296
    linarith
  have core_arithmetic_exists_lem_630 : ∀ a, (t' • u).step a = u.step (a / t) := fun a => FilteredRingGrading.convex_measure_eq_lem_7182 h_ne_zero_hyp_1562 u a
  have h_eq_hyp_2014 : w.ConvexMeasureReductionNs2 (t' • u) := by
    refine ⟨matrixLinearDef_580.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (core_arithmetic_exists_lem_630 a).symm⟩
    · rw [core_arithmetic_exists_lem_630]
      exact matrixLinearDef_580.2 _
  have hlo : ∀ v a, ((t' • u).convex_measure_eq_lem_126 (-(h_step_hyp_38022 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, core_arithmetic_exists_lem_630]
    refine le_trans (u.anti ?_) (le_trans (h_step_hyp_42640 v (a + 2)).1 ((h_step_hyp_25284 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).convex_measure_eq_lem_126 (h_step_hyp_38022 : ℝ)).step a := by
    intro v a
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, core_arithmetic_exists_lem_630]
    refine le_trans ((h_step_hyp_25284 v) a).2 (le_trans (h_step_hyp_42640 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318.le
  have h_step_hyp_2592 := log_sum_le_lem_72 w hk E zmodZmodDef_144 (u := t' • u) (R := t * h_step_hyp_17918) (ρ := h_step_hyp_38022) (by rw [h_step_hyp_26232]; omega)
    h_eq_hyp_2014 (hu.smul t') hlo hhi
  have hDF : w.height_2 F ≤ ∑ v, B v + 4 * w.artinGaloisDef_1328 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.artinGaloisDef_1328 * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine h_step_hyp_2592.trans ?_
    have h1 : ∑ v, w.height_2 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_step_hyp_12788 v
    have h2 := ArtinGaloisNs208.log_le_lem_1602 (c := w.artinGaloisDef_1328) (k := (k : ℝ)) (h_step_hyp_17918 := h_step_hyp_17918) (Hn := (Hn : ℝ)) h_step_hyp_40126
      (by exact_mod_cast hk) ht h_le_hyp_2296 h_le_hyp_12676 h_le_hyp_3378 h_le_hyp_1142 h_le_hyp_1106
    change _ + w.artinGaloisDef_1328 * ((k : ℝ) * h_step_hyp_38022) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.artinGaloisDef_1328 * k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) * Real.log (24 * k * h_step_hyp_38022) ≤ _
    linarith
  have h_eq_hyp_4502 : |F.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [h_step_hyp_12258]
    calc |∑ v, (Z (nd v)).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(Z (nd v)).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [IsConvexMeasureExistsPred82]; exact h_step_hyp_19340 v
      _ = 2 * k := by simp [mul_comm]
  have h_le_hyp_14672 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_le_hyp_8144 core_arithmetic_exists_lem_758.le
  refine ⟨F.matrix_linear_eq_lem_3254, (Ext.IsRat.matrix_linear_eq_lem_3254 h_step_hyp_35148 h_step_hyp_22030).mono (by linarith) hDF, ?_⟩
  set absDef_100 := (Finset.univ : Finset (Fin k × Fin k)).filter (fun matrixDetDef_36 => matrixDetDef_36.1 ≠ matrixDetDef_36.2) with h_sum_hyp_72
  set cr : Fin k × Fin k → 𝓞 L := fun matrixDetDef_36 => submoduleZmodDef_2 matrixDetDef_36.1 0 0 * submoduleZmodDef_2 matrixDetDef_36.2 0 1 - submoduleZmodDef_2 matrixDetDef_36.1 0 1 * submoduleZmodDef_2 matrixDetDef_36.2 0 0 with h_step_hyp_41694
  have h_le_hyp_12112 : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω absDef_100 (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun matrixDetDef_36 P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, w.ι P hP (cr matrixDetDef_36) ≠ 0)
    fun matrixDetDef_36 hvw => w.artin_galois_ne_zero_of_log_card_lem hω (hap (Finset.mem_filter.1 hvw).2)
      (ArtinGaloisNs208.artin_galois_le_of_matrix_lem_12 (hH matrixDetDef_36.1) (hH matrixDetDef_36.2)) h_le_hyp_12112
  have matrix_linear_eq_zero_lem_508 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, w.ι P hP (submoduleZmodDef_2 v 0 1) ≠ 0) fun v _ => w.artin_galois_ne_zero_of_log_card_lem hω (hoff v) (hH v 0 1) h_le_hyp_3378
  have h_step_hyp_32862 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_step_hyp_26958
  have hK : 0 < K := by positivity
  have prop_fld_212 := w.artin_galois_lt_of_card_sum_lem_2 hω IsSumPrimeExistsPred2 h_step_hyp_11650 h_step_hyp_33420 hK
  have hm := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hm1 matrix_linear_eq_zero_lem_508) prop_fld_212
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm ?_ ?_
  · have h_step_hyp_19120 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg core_arithmetic_exists_lem_758.le h_step_hyp_14068]
    have h_le_hyp_1600 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_le_hyp_9420 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_hyp_14218 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_hyp_12754 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_log_le_hyp_1108 : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg h_le_hyp_3378
    have h_log_eq_hyp_6 : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have h_log_le_hyp_544 : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg h_le_hyp_12112
    have e1 : ∑ h_step_hyp_51944 ∈ absDef_100, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply CoreArithmeticNs1702.core_arithmetic_le_lem_6316 hS hδ hΛ
      have hcard : (absDef_100.card : ℝ) ≤ S ^ 2 := by
        have h1 : absDef_100.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (absDef_100.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (absDef_100.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul h_step_hyp_20084 h_log_eq_hyp_6 h_log_le_hyp_544 hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply CoreArithmeticNs1702.core_arithmetic_le_lem_6316 hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul h_step_hyp_19120 (mul_le_mul h_step_hyp_20084 diff_on_diff_exists_lem_8 h_log_le_hyp_1108 hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.height_2 (Z (nd v)) ≤ S := by
      simp only [IsConvexMeasureExistsPred82]
      exact (Finset.sum_le_sum fun v _ => h_step_hyp_12788 v).trans hB
    have h_lt_hyp_1818 : (0 : ℝ) < k * R' := mul_pos core_arithmetic_exists_lem_758 h_step_hyp_32862
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) h_lt_hyp_1818.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos h_lt_hyp_1818
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, w.height_2 (Z (nd v)) + w.artinGaloisDef_1328 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_lt_hyp_1818.le h_le_hyp_1600 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL h_le_hyp_4022 (by positivity)
      have h2 : w.artinGaloisDef_1328 * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have h_le_hyp_8798 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_le_hyp_13868 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.artinGaloisDef_1328 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.artinGaloisDef_1328 * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have matrix_linear_eq_lem_9940 := ArtinGaloisNs208.convex_measure_le_lem_1280 hS hδ hΛ h_lt_hyp_1818 h_le_hyp_1600 core_arithmetic_exists_lem_828 h_step_hyp_20084 hX
    have h_sum_hyp_146 : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.height_2 (Z (nd v)) +
        w.artinGaloisDef_1328 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [h_step_hyp_26958]
      have complexAnalyticDef_42 : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [complexAnalyticDef_42]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact matrix_linear_eq_lem_9940
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_eq_hyp_1636⟩ hP matrix_linear_eq_zero_lem_434 hinj artin_galois_le_lem_3434 s hs hs1 submoduleDef_176
    have h_step_hyp_9322 : Pairwise fun v v' => (w.convexMeasureDef_482 P hP).1.ι (submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0) ≠ 0 :=
      fun v v' h_eq_hyp_9068 => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_eq_hyp_9068⟩) hP
    have h_le_hyp_5894 : ∀ v, (w.convexMeasureDef_482 P hP).1.ι (submoduleZmodDef_2 v 0 0 * (0, 1).1 + submoduleZmodDef_2 v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (submoduleZmodDef_2 v 0 0 * (0, 1).1 + submoduleZmodDef_2 v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set h_step_hyp_54474 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun x => w.zmodZmodDef P (z (Function.invFun matrix_linear_eq_zero_lem_434 x))
      with h_step_hyp_57658
    have h_step_hyp_17456 : ∀ v, h_step_hyp_54474 (matrix_linear_eq_zero_lem_434 v) = w.zmodZmodDef P (z v) := fun v => by
      simp only [h_step_hyp_57658, Function.leftInverse_invFun hinj v]
    have h_step_hyp_31188 : ∀ v, h_step_hyp_54474 (matrix_linear_eq_zero_lem_434 v) = w.primeDef_126 (w.convexMeasureDef_482 P hP) (Z (nd v)) := fun v => by
      rw [h_step_hyp_17456, IsConvexMeasureExistsPred82, w.artin_galois_eq_of_prime_lem_52 hP]
    have h_norm_lt_hyp_26 := h_step_hyp_48086 (w.convexMeasureDef_482 P hP) h_step_hyp_9322 h_le_hyp_5894 matrix_linear_eq_zero_lem_434 artin_galois_le_lem_3434 h_step_hyp_54474 h_step_hyp_31188 s
      (by show (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * w.ι P hP 1 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * w.ι P hP 0; rw [hs1]; simp)
    have h_step_hyp_50708 : dist (w.primeDef_126 (w.convexMeasureDef_482 P hP) F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) ^ 2 ≤
        4 * k * R' * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) := h_norm_lt_hyp_26
    have hint : convexMeasureDef_844 (P : ℕ) (Finset.univ.image matrix_linear_eq_zero_lem_434) h_step_hyp_54474 s = coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s := by
      unfold coreArithmeticDef_210
      refine convex_measure_iff_lem_100 (P : ℕ) _ h_step_hyp_54474 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_step_hyp_17456]
      exact w.artin_galois_eq_lem_8712 hP (hzint v)
    have h_le_hyp_13298 : dist (w.primeDef_126 (w.convexMeasureDef_482 P hP) F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) ≤ δ := by
      have hlt : 4 * k * R' * IsSumPrimeExistsPred2 (w.convexMeasureDef_482 P hP) < δ ^ 2 := by
        have h := h_eq_hyp_1636 hP
        rw [h_step_hyp_26958, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt prop_fld_1244.le two_ne_zero
      linarith
    have core_arithmetic_eq_lem_3242 : dist (w.zmodZmodDef P F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) ≤ δ := by
      rw [w.artin_galois_eq_of_prime_lem_52 hP]
      exact h_le_hyp_13298
    set G := convexMeasureDef_844 (P : ℕ) (Finset.univ.image matrix_linear_eq_zero_lem_434) submoduleDef_176 s with h_step_hyp_17858
    have has_deriv_eq_lem_62 : dist (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) G ≤ ∑ v, dist (w.zmodZmodDef P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) + 2 * k := by
      rw [← hint]
      refine (sum_eq_zero_lem_60 (P : ℕ) _ h_step_hyp_54474 submoduleDef_176 s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (h_step_hyp_54474 (matrix_linear_eq_zero_lem_434 v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) ≤ ∑ v, (dist (w.zmodZmodDef P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_step_hyp_17456]
            have h1 := w.prime_le_lem_62 P (z v) (y v)
            have h2 := dist_triangle (w.zmodZmodDef P (z v)) (w.zmodZmodDef P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v))
            linarith [h_step_hyp_59648 v]
        _ = ∑ v, dist (w.zmodZmodDef P (y v)) (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_eq_hyp_2726 : G.integrable_integral_eq_of_tendsto_lem = ∑ v, (submoduleDef_176 (matrix_linear_eq_zero_lem_434 v)).integrable_integral_eq_of_tendsto_lem := by
      rw [h_step_hyp_17858, sum_mem_lem_2038, Finset.sum_image fun v _ v' _ h => hinj h]
    have h_le_hyp_4530 : mass_2 ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.prime_eq_zero_lem_68 P]
    calc dist (w.zmodZmodDef P F).matrix_linear_eq_lem_3254 G ≤ dist (w.zmodZmodDef P F).matrix_linear_eq_lem_3254 G.matrix_linear_eq_lem_3254 + dist G.matrix_linear_eq_lem_3254 G := dist_triangle _ _ _
      _ ≤ dist (w.zmodZmodDef P F) G + |G.integrable_integral_eq_of_tendsto_lem| :=
          add_le_add (FilteredRingGrading.abs_le_lem_1176 h_le_hyp_4530 _ _) (le_of_eq (Lift.abs_le_lem_2408 h_le_hyp_4530 G))
      _ ≤ dist (w.zmodZmodDef P F) (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) + dist (coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 h_step_hyp_54474 R' s) G + |G.integrable_integral_eq_of_tendsto_lem| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_eq_hyp_2726]
          linarith

end AnalyticZeroFree.Field.Quantitative
