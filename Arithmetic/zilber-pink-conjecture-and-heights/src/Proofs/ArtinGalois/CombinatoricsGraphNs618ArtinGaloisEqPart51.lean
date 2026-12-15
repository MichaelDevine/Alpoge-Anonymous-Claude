module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists22
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt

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

private theorem artin_galois_eq_of_prime_lem_80 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.zmodZmodDef P (c • y) = c • w.zmodZmodDef P y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  split_ifs with hP
  · exact CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ c y
  · simp

private theorem artin_galois_le_lem_3194 {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have h_lt_hyp_1430 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_eq_hyp_7130 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢
    linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_step_hyp_40434 : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  refine ⟨val_fld_2938, by linarith, by linarith, by linarith⟩

private theorem log_le_lem_1610 {S c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have h_ne_zero_hyp_608 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have val_fld_1682 : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have val_fld_6544 : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith [mul_le_mul_of_nonneg_left val_fld_6544 hc0]⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have h_le_hyp_11598 : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h_le_hyp_11598]

private theorem artin_galois_le_of_prime_lem_8 (w : CombinatoricsGraphNs232 L) {a : w.W.M.F} {R h_poly_hyp_20 S δ : ℝ} (ha : w.IsRat a R h_poly_hyp_20) (hR : 0 ≤ R)
    (h_mvpoly_poly_ne_zero_hyp : 0 ≤ h_poly_hyp_20) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (core_arithmetic_eq_lem_15176 : ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * h_poly_hyp_20) ∧ ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc h_mvpoly_poly_ne_zero_hyp),
    fun P hP => ?_⟩
  rw [artin_galois_eq_of_prime_lem_80, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul hc (core_arithmetic_eq_lem_15176 P hP) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem convex_measure_prop_lem_1492 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {Q δ : ℝ} (hQ : 100 ≤ Q) (h_eq_hyp_6320 : w.artinGaloisDef_1328 ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {CoreArithmeticNs286 h_step_hyp_31594 MatrixLinearNs2072 matrixDetMatrixDef_18 : ℝ} (h_le_hyp_12520 : CoreArithmeticNs286 ≤ Q)
    (hRb : h_step_hyp_31594 ≤ Q) (hBc : MatrixLinearNs2072 ≤ Q) (h_step_hyp_18248 : matrixDetMatrixDef_18 ≤ Q) (hc : w.IsRat c CoreArithmeticNs286 MatrixLinearNs2072) (hb : w.IsRat b h_step_hyp_31594 matrixDetMatrixDef_18)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.ConvexMeasureNs2124 ε fun P => dist (w.zmodZmodDef P c) (t P) ≤ e) (hbu : ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (CoreArithmeticNs286 + h_step_hyp_31594 + δ) (MatrixLinearNs2072 + matrixDetMatrixDef_18 + 10 * w.artinGaloisDef_1328 * (CoreArithmeticNs286 + h_step_hyp_31594 + 1) * Real.log Q) ∧
      ω.ConvexMeasureNs2124 (ε + δ) fun P => dist (w.zmodZmodDef P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := log_exists_lem_22 w ω hω hQ h_eq_hyp_6320 hδ hδ₁ h_le_hyp_12520 hRb hBc h_step_hyp_18248 hΛ hc hb
  refine ⟨c', hc', ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hct hm) le_rfl fun P hP h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := convex_measure_eq_lem_7224 (w.zmodZmodDef P c) (w.zmodZmodDef P b) (t P) (u P)
  have h4 := dist_triangle (w.zmodZmodDef P c') (w.zmodZmodDef P c ⊞₂ w.zmodZmodDef P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

private theorem abelian_heights_le_lem_740 {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (prop_fld_1940 : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have val_fld_3972 : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right prop_fld_1940 (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have h_step_hyp_27468 : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX h_le_hyp_4022).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have h_step_hyp_48100 : 10 * c * ((R + 240 * S ^ 3 + 1) * L) ≤ 10 * c * (992 * S ^ 3 * (2 * S)) :=
    mul_le_mul_of_nonneg_left h_step_hyp_27468 (by positivity)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    have : S ^ 3 * S = S ^ 4 := by ring
    have h_le_hyp_12202 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcp := mul_le_mul_of_nonneg_left matrix_linear_eq_of_mvpoly_poly_lem_444 hc0
  have e1 : 10 * c * (R + 240 * S ^ 3 + 1) * L = 10 * c * ((R + 240 * S ^ 3 + 1) * L) := by ring
  rw [e1]
  nlinarith

private theorem matrix_linear_prop_of_mvpoly_poly_lem_8 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {S G B k : ℝ} (hS : 100 ≤ S)
    (h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S) (val_fld_5206 : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (diff_on_diff_exists_lem_8 : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (prop_fld_1940 : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.artinGaloisDef_1328) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.artinGaloisDef_1328 * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.ConvexMeasureNs2124 ε fun P => dist (w.zmodZmodDef P c) (t P) ≤ e) (hbu : ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.artinGaloisDef_1328) * S ^ 4) ∧
      ω.ConvexMeasureNs2124 (ε + S⁻¹ ^ 10) fun P => dist (w.zmodZmodDef P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨val_fld_2938, h_step_hyp_54854, h_step_hyp_28174, h_le_hyp_7698⟩ := artin_galois_le_lem_3194 hS val_fld_5206
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by have := w.val_fld_6436.hundred; linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have val_fld_3972 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have h_le_hyp_14260 : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have h_eq_hyp_6320 : w.artinGaloisDef_1328 ≤ G ^ 2 := by linarith
  have h_le_hyp_3542 : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have h_step_hyp_48100 : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans val_fld_5206) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) h_step_hyp_48100
  have h_le_hyp_14308 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      _ ≤ ω.Λ := hΛ
  have h_le_hyp_4022 : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have h_le_hyp_7528 : (0 : ℝ) ≤ S ^ 3 := by positivity
  have val_fld_1558 : (0 : ℝ) ≤ S ^ 4 := by positivity
  have h_le_hyp_8930 : w.artinGaloisDef_1328 * S ^ 4 ≤ S ^ 5 := by
    have : S ^ 5 = S * S ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_mem_hyp_1054 val_fld_1558
  have core_arithmetic_exists_lem_758 : k * (10 ^ 5 * w.artinGaloisDef_1328) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.artinGaloisDef_1328) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 : k * (w.artinGaloisDef_1328 * S ^ 4) ≤ 3 * S ^ 5 :=
        (mul_le_mul_of_nonneg_left h_le_hyp_8930 hk).trans (mul_le_mul_of_nonneg_right prop_fld_1940 (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.artinGaloisDef_1328 * S ^ 4 := by positivity
      nlinarith
  have h_le_hyp_12520 : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right prop_fld_1940 h_le_hyp_7528]
  have hBc : B + k * (10 ^ 5 * w.artinGaloisDef_1328) * S ^ 4 ≤ G ^ 2 := by
    have h5 : 0 ≤ S ^ 5 := by positivity
    rcases core_arithmetic_exists_lem_758 with h | h <;> nlinarith
  have h_step_hyp_18248 : 2 * w.artinGaloisDef_1328 * S ^ 2 ≤ G ^ 2 := by
    have : w.artinGaloisDef_1328 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right h_mem_hyp_1054 (by positivity)
    have e : S * S ^ 2 = S ^ 3 := by ring
    linarith
  obtain ⟨c', hc', hm⟩ :=
    convex_measure_prop_lem_1492 w ω hω hQ h_eq_hyp_6320 h_le_hyp_3542 hδ1 h_le_hyp_14308 h_le_hyp_12520 (by linarith) hBc h_step_hyp_18248 hc hb hct hbu
  obtain ⟨h1, h2⟩ := abelian_heights_le_lem_740 (B := B) (c := w.artinGaloisDef_1328) hS h_le_hyp_4022 hL hδ1 prop_fld_1940 hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

private theorem witt_subspace_le_lem_1008 {S c : ℝ} (hS : 100 ≤ S) (h_mem_hyp_1054 : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have h_le_hyp_11474 : S ^ 5 ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_mvpoly_poly_hyp_42 : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h_le_hyp_14442 : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have h_le_hyp_8930 : c * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right h_mem_hyp_1054 (by positivity)
    have matrix_linear_eq_lem_8308 : S * S ^ 4 = S ^ 5 := by ring
    have : S ^ 30 = S ^ 5 * S ^ 25 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 5)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [h_mvpoly_poly_hyp_42, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem CombinatoricsGraphNs232.artin_galois_exists_lem_558 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : towerBound → Γ} {X' : towerBound → Γ'}
    (IsConvexMeasureExistsPred82 : Loc Z) (hX' : Loc X') (h_mem_hyp_2262 : H Z ≤ S ^ 2) (h_cont_hyp_184 : H X' ≤ S ^ 2) {I I' : Finset CombinatoricsGraphNs16}
    (hI : H (IsPrimeLePred116 I) ≤ S ^ 2) (hI' : H (IsPrimeLePred116 I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P =>
      dist (w.zmodZmodDef P y) ((((w.zmodZmodDef P y₀ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂
        T • convexMeasureDef_424 (w.A.res P) I) ⊞₂ θ • convexMeasureDef_424 (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨⟨hS, h_step_hyp_57512, h_log_le_hyp_990, hΛ⟩, hω, h_le_hyp_7092⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_13652 := w.val_fld_6436.hundred
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_hyp_7092
  have val_fld_5206 : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_step_hyp_57512
  obtain ⟨hr0, hr, infPlaceFinPlaceDiscrDef, hh⟩ := log_le_lem_1610 hS hc0
  have prop_fld_1244 : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset CombinatoricsGraphNs16, H (IsPrimeLePred116 J) ≤ S ^ 2 → norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.W J) ≤ S := fun J matrix_eq_zero_lem_168 => by
    have h := (convex_measure_eq_lem_1878 (W := w.W) J).2
    nlinarith [convex_measure_eq_zero_lem_728 (convexMeasureDef_424 w.W J)]
  obtain ⟨a1, polynomial_rings_lt_lem_106, -, hv1⟩ := prime_le_of_log_lem w hX' hS1 prop_fld_1244 hδ1 h_cont_hyp_184
  obtain ⟨a2, matrix_linear_eq_lem_2406, -, matrix_linear_eq_lem_4296⟩ := prime_le_of_log_lem w IsConvexMeasureExistsPred82 hS1 prop_fld_1244 hδ1 h_mem_hyp_2262
  obtain ⟨a3, polynomial_rings_eq_lem_5864, -, h_log_le_hyp_782⟩ := prime_le_of_log_lem_6 w I hS1 prop_fld_1244 hδ1 (hn I hI)
  obtain ⟨polynomial_rings_le_lem_1128, ha4, -, h_val_hyp_28⟩ := prime_le_of_log_lem_6 w I' hS1 prop_fld_1244 hδ1 (hn I' hI')
  obtain ⟨hb1, h_step_hyp_54746⟩ := artin_galois_le_of_prime_lem_8 w polynomial_rings_lt_lem_106 hr0 infPlaceFinPlaceDiscrDef hv1 hθ
  obtain ⟨hb2, h_step_hyp_33714⟩ := artin_galois_le_of_prime_lem_8 w matrix_linear_eq_lem_2406 hr0 infPlaceFinPlaceDiscrDef matrix_linear_eq_lem_4296 hT
  obtain ⟨h_mem_hyp_4052, h_step_hyp_55030⟩ := artin_galois_le_of_prime_lem_8 w polynomial_rings_eq_lem_5864 hr0 infPlaceFinPlaceDiscrDef h_log_le_hyp_782 hT
  obtain ⟨h_step_hyp_38566, h_step_hyp_14204⟩ := artin_galois_le_of_prime_lem_8 w ha4 hr0 infPlaceFinPlaceDiscrDef h_val_hyp_28 hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.artinGaloisDef_1328) * S ^ 4) :=
    hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.ConvexMeasureNs2124 0 fun P => dist (w.zmodZmodDef P y₀) (w.zmodZmodDef P y₀) ≤ 0 :=
    ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := matrix_linear_prop_of_mvpoly_poly_lem_8 w ω hω hS h_mem_hyp_1054 val_fld_5206 hB h_log_le_hyp_990 hΛ (by norm_num) hy (hb1.mono hr hh) m0 h_step_hyp_54746
  obtain ⟨c2, norm_le_lem_26, log_sum_prod_exists_lem⟩ :=
    matrix_linear_prop_of_mvpoly_poly_lem_8 w ω hω hS h_mem_hyp_1054 val_fld_5206 hB h_log_le_hyp_990 hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 h_step_hyp_33714
  obtain ⟨matrix_linear_eq_lem_12938, hc3, abelian_heights_eq_lem_2914⟩ :=
    matrix_linear_prop_of_mvpoly_poly_lem_8 w ω hω hS h_mem_hyp_1054 val_fld_5206 hB h_log_le_hyp_990 hΛ (by norm_num) norm_le_lem_26 (h_mem_hyp_4052.mono hr hh) log_sum_prod_exists_lem h_step_hyp_55030
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426, val_fld_1812⟩ :=
    matrix_linear_prop_of_mvpoly_poly_lem_8 w ω hω hS h_mem_hyp_1054 val_fld_5206 hB h_log_le_hyp_990 hΛ (by norm_num) hc3 (h_step_hyp_38566.mono hr hh) abelian_heights_eq_lem_2914 h_step_hyp_14204
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := witt_subspace_le_lem_1008 hS h_mem_hyp_1054
  refine ⟨combinatoricsGraphDef_634, h_eq_hyp_1426.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact ConvexMeasureNs10.ConvexMeasureNs2124.mono ω val_fld_1812 (by linarith) fun P _ h => h.trans (by linarith)

end AnalyticZeroFree.Field.Quantitative
