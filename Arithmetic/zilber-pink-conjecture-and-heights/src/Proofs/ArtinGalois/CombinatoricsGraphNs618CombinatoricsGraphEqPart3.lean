module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ArtinGaloisNs2440

variable {L : Type} [Field L] [NumberField L]

theorem combinatorics_graph_eq_zero_lem_558 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem coeff_le_lem_88 (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have h_ne_zero_hyp_280 : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have abelian_heights_eq_lem_1782 : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) h_ne_zero_hyp_280)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) h_ne_zero_hyp_280)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

theorem coeff_le_lem_146 (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := coeff_le_lem_88 (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

theorem coeff_sum_prod_le_lem {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have core_arithmetic_eq_of_has_deriv_lem_2 : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    have := coeff_le_lem_146 (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

def IsMatrixCoeffSumLePred {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, ConvexMeasureNs2026.matrixMatrixDef_274 (submoduleZmodDef_2 v) 0 ^ (2 * R v)

theorem coeff_sum_le_of_matrix_lem {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((IsMatrixCoeffSumLePred submoduleZmodDef_2 R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [combinatorics_graph_eq_zero_lem_558]
  have := coeff_sum_prod_le_lem (fun v => submoduleZmodDef_2 v 0 0) (fun v => submoduleZmodDef_2 v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [IsMatrixCoeffSumLePred, ConvexMeasureNs2026.matrixMatrixDef_274] using this

theorem sum_le_of_matrix_lem_20 {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((ConvexMeasureNs2026.matrixCoeffDef_6 (IsMatrixCoeffSumLePred submoduleZmodDef_2 R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [ConvexMeasureNs2026.matrixCoeffDef_6, coeff_mul_X_pow']
  split_ifs
  · exact coeff_sum_le_of_matrix_lem submoduleZmodDef_2 R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [combinatorics_graph_eq_zero_lem_558] using this

end ArtinGaloisNs2440

namespace ArtinGaloisNs2440

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem matrix_le_lem_182 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem artin_galois_eq_lem_1804 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e e' : ℕ) : h.W.ConvexMeasureNs104 (E.matrix_linear_le_lem_1634 e e') := by
  unfold ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1634
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (CoreArithmeticNs170.ConvexMeasureNs104.bot _) (fun _ h1 _ h2 => CoreArithmeticNs170.ConvexMeasureNs104.sup h1 h2) ?_
  intro i _
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (matrix_le_lem_182 h E e)

theorem artin_galois_eq_lem_4974 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e e' : ℕ) :
    ConvexMeasureNs2026.matrixCoeffDef_6 E.matrix_linear_le_lem_1336 e e' = toF (ConvexMeasureNs2026.matrixCoeffDef_6 (IsMatrixCoeffSumLePred E.submoduleZmodDef_2 E.R) e e') := by
  show _ = (ConvexMeasureNs2026.matrixCoeffDef_6 (IsMatrixCoeffSumLePred E.submoduleZmodDef_2 E.R) e e').map (algebraMap (𝓞 L) L)
  rw [ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  congr 1
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1336, IsMatrixCoeffSumLePred, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [ConvexMeasureNs2026.matrixMatrixDef_274, toF, Matrix.map_apply]

end ArtinGaloisNs2440

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

open ArtinGaloisNs2440 in
theorem artin_galois_le_lem_560 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 →
    -h.sumDef_304 (E.matrix_linear_le_lem_2438 e e) ≤ -h.sumDef_304 (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)) + logSumDef_24 h c E 1 := by
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hreg⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  have h_step_hyp_27606 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  have h_le_hyp_15032 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 matrix_linear_eq_lem_6442
  have hF : E.matrix_linear_le_lem_2438 e e =
      (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)).tensorLiouvilleDef_10 (toF (ConvexMeasureNs2026.matrixCoeffDef_6 (IsMatrixCoeffSumLePred E.submoduleZmodDef_2 E.R) e (e + 2 * E.PolynomialRingsNs1248))) := by
    rw [← artin_galois_eq_lem_4974 h E]
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_le_lem_2438, min_eq_left (by omega : e ≤ 2 * E.PolynomialRingsNs1248 + 1)]
  have h_le_hyp_1782 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_hyp_48424 : E.PolynomialRingsNs1248 = ∑ v, E.R v := rfl
  have h_step_hyp_7268 : ∀ i j, NumberField.house
      (((ConvexMeasureNs2026.matrixCoeffDef_6 (IsMatrixCoeffSumLePred E.submoduleZmodDef_2 E.R) e (e + 2 * E.PolynomialRingsNs1248)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248) := by
    intro i j
    have := sum_le_of_matrix_lem_20 E.submoduleZmodDef_2 E.R h_le_hyp_1782 (fun v a b => E.bound v a b) e _ i j
    rwa [← h_step_hyp_48424] at this
  have h_le_hyp_2962 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248) := by nlinarith
  have key := h.toExt.log_card_le_of_matrix_lem_2 (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)) (artin_galois_eq_lem_1804 h E e _)
    (ConvexMeasureNs2026.matrixCoeffDef_6 (IsMatrixCoeffSumLePred E.submoduleZmodDef_2 E.R) e (e + 2 * E.PolynomialRingsNs1248)) hN (hreg _ _ h_step_hyp_7268)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ)) * Real.log (artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248)) +
      3 * coreArithmeticDef_2634 (e + 2 * (e + 2 * E.PolynomialRingsNs1248)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ))) * Real.log (Fintype.card h.D) ≤
      logSumDef_24 h (4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have val_fld_5594 : 0 ≤ 4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast (by omega : 1 ≤ E.PolynomialRingsNs1248)
    have h_lt_hyp_1600 : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have h_step_hyp_54484 : (e : ℝ) ≤ 2 * E.PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
    set x : ℝ := (E.PolynomialRingsNs1248 : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have h_le_hyp_15396 : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have h_le_hyp_13276 : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) h_le_hyp_15396
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have h_log_le_hyp_790 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have h_log_le_hyp_620 : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have h_log_le_hyp_632 : Real.log (artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248)) =
        Real.log artinGaloisDef_1328 + 2 * (E.PolynomialRingsNs1248 : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.PolynomialRingsNs1248) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.PolynomialRingsNs1248) ≤ 10 * x := by linarith
    have ideal_iff_lem_88 : coreArithmeticDef_2634 (e + 2 * (e + 2 * E.PolynomialRingsNs1248)) ≤ 10 * x * (5 * ℓ) := by
      unfold coreArithmeticDef_2634
      push_cast
      have diff_on_diff_exists_lem_8 : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.PolynomialRingsNs1248))) ≤ 5 * ℓ := by
        have h_step_hyp_57408 : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [h_step_hyp_57408]
        apply Real.log_le_log (by linarith)
        have h_le_hyp_5664 : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_15396 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_le_hyp_5664 (by linarith)
        nlinarith
      have h_log_le_hyp_998 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.PolynomialRingsNs1248))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by linarith)
    have h_le_hyp_8530 : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_8530 (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have h_eq_hyp_1636 : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ) ≤ 4 * x := by linarith
    have h_ne_zero_hyp_1368 : 0 ≤ (e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ) := by linarith
    have h_log_le_hyp_1140 : ((e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ)) * Real.log artinGaloisDef_1328 ≤ 4 * Real.log artinGaloisDef_1328 * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA h_step_hyp_27606
      have := mul_le_mul_of_nonneg_left hP1 h_step_hyp_27606
      linarith
    have h_log_hyp_516 : ((e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ)) * (2 * (E.PolynomialRingsNs1248 : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.PolynomialRingsNs1248 : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) h_log_le_hyp_620 h_log_le_hyp_790 (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) h_log_le_hyp_790) (by linarith)
      linarith
    have matrix_linear_le_lem_2088 : 3 * coreArithmeticDef_2634 (e + 2 * (e + 2 * E.PolynomialRingsNs1248)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have matrix_linear_lt_lem_352 : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.PolynomialRingsNs1248 : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 h_le_hyp_15032
      have := mul_le_mul_of_nonneg_left hP1 h_le_hyp_15032
      linarith
    have hS := log_sum_le_lem_48 h E
    have h_eq_hyp_4688 : logSumDef_24 h (4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.height_2 (E.z v)) +
          (4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [logSumDef_24, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log artinGaloisDef_1328 + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.height_2 (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [h_log_le_hyp_632, mul_add, h_eq_hyp_4688]
    linarith
  linarith

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
