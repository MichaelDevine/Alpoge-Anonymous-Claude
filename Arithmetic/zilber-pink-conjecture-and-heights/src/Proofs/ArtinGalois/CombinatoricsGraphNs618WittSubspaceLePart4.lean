module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs116

theorem witt_subspace_le_lem_1076 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem matrix_le_lem_216 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.tau_2 t S := by
  unfold MatrixLinearNs110.tau_2 MatrixLinearNs110.matrixMatrixPrimeDef_2
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem poly_matrix_eq_lem_2 (i e e' : ℕ) :
    (toF (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  simp

theorem poly_matrix_prop_lem (i e e' : ℕ) :
    IsAbsMatrixLePred (matrixDef_8 h.b (toF (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [poly_matrix_eq_lem_2]
  intro p q
  simp only [matrixDef_8, ConvexMeasureNs2026.matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem exp_sum_le_lem_26 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e e' i : ℕ) :
    h.W.ConvexMeasureNs104 ((E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.sumDef_304 ((E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.sumDef_304 (E.polynomialRingsDef_1168 e) + (2 * coreArithmeticDef_2634 (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := witt_subspace_le_lem_1076 h E e
  refine ⟨CoreArithmeticNs170.ConvexMeasureNs104.map _ hG, ?_⟩
  have core_arithmetic_eq_lem_15176 := h.toExt.log_card_le_of_matrix_lem (E.polynomialRingsDef_1168 e) hG (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (poly_matrix_prop_lem h i e e')
  rw [poly_matrix_eq_lem_2] at core_arithmetic_eq_lem_15176
  have hk := h.toExt.artin_galois_le_lem_2254
    (E.polynomialRingsDef_1168 e ⊓ (⊥ : h.W.M.Sub (Fin e')).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial L) ^ i) e e'))
    (CoreArithmeticNs170.ConvexMeasureNs104.inf hG (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot _)))
  have ht : 0 ≤ h.A.tau_2 (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.polynomialRingsDef_1168 e)) / Fintype.card h.D :=
    div_nonneg (matrix_le_lem_216 h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at core_arithmetic_eq_lem_15176
  linarith

theorem matrix_card_le_lem_2 {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.ConvexMeasureNs104 (T i)) {B : ℝ} (hB : ∀ i, -h.sumDef_304 (T i) ≤ B) (s : Finset ι) :
    h.W.ConvexMeasureNs104 (s.sup T) ∧ -h.sumDef_304 (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨CoreArithmeticNs170.ConvexMeasureNs104.bot _, by rw [h.toExt.sum_eq_zero_lem_260]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨CoreArithmeticNs170.ConvexMeasureNs104.sup (hT a) hw, ?_⟩
    have h1 := h.card_sum_le_lem_8 (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.artin_galois_le_lem_2254 _ (CoreArithmeticNs170.ConvexMeasureNs104.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem log_le_lem_942 (m : ℕ) : coreArithmeticDef_2634 m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold coreArithmeticDef_2634
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem log_abs_le_lem_158 {x e ld S MatrixLinearNs1324 G J h_step_hyp_34464 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (matrix_linear_eq_lem_6442 : e ≤ 2 * x) (h_diff_hyp_84 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_step_hyp_54720 : 1 / 2 ≤ MatrixLinearNs1324) (ideal_iff_lem_88 : h_step_hyp_34464 ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * h_step_hyp_34464 + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * MatrixLinearNs1324) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have h_le_hyp_12986 : m ≤ 6 * n := by linarith
  have h_le_hyp_15020 : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have h_le_hyp_74 : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right h_le_hyp_12986 h_diff_hyp_84
  have hA : 2 * h_step_hyp_34464 + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have h_step_hyp_6948 : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have h_step_hyp_60530 : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * h_step_hyp_34464 + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA h_step_hyp_60530
  have val_fld_2436 : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_6948
  have h_step_hyp_17926 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_le_hyp_13720 : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right h_step_hyp_17926 h_diff_hyp_84
  have val_fld_5392 : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * MatrixLinearNs1324) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * MatrixLinearNs1324 := mul_le_mul_of_nonneg_left h_step_hyp_54720 (by positivity)
    linarith
  have h_le_hyp_668 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have matrix_linear_eq_lem_5150 : (2 * x + 1) * (G + (2 * h_step_hyp_34464 + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * h_step_hyp_34464 + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end ArtinGaloisNs116

open ArtinGaloisNs116 in
theorem artin_galois_le_lem_1150 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 →
    -h.sumDef_304 (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)) ≤ (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * -h.sumDef_304 (E.polynomialRingsDef_1168 e) + logSumDef_24 h c E 1 := by
  have h_diff_hyp_84 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 matrix_linear_eq_lem_6442 => ?_⟩
  have matrix_eq_zero_lem_168 : E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248) = Finset.univ.sup (fun i : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) =>
      (E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.PolynomialRingsNs1248))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (matrix_card_le_lem_2 h (fun i : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) =>
      (E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixCoeffDef_6 ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.PolynomialRingsNs1248)))
    (fun i => (exp_sum_le_lem_26 h E e _ i).1) (fun i => (exp_sum_le_lem_26 h E e _ i).2) Finset.univ).2
  rw [← matrix_eq_zero_lem_168] at key
  have hc : e + 2 * E.PolynomialRingsNs1248 - e + 1 = 2 * E.PolynomialRingsNs1248 + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.PolynomialRingsNs1248 := by omega
  have hx : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast hR
  have h_lt_hyp_1600 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h_step_hyp_54484 : (e : ℝ) ≤ 2 * E.PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by nlinarith
  have h_step_hyp_54720 : 1 / 2 ≤ Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have ideal_iff_lem_88 := log_le_lem_942 (e + (e + 2 * E.PolynomialRingsNs1248))
  push_cast at ideal_iff_lem_88
  unfold logSumDef_24
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact log_abs_le_lem_158 hx h_lt_hyp_1600 h_step_hyp_54484 h_diff_hyp_84 (log_sum_le_lem_48 h E) h_step_hyp_54720 ideal_iff_lem_88 key

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
