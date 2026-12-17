import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceIdealEq24
import Proofs.NumberField.NumberFieldPlaceIdealEq20
import Proofs.NumberField.NumberFieldPlaceFinrankEq45
import Proofs.NumberField.NumberFieldPlaceIdealEq25
import Proofs.Calculus.ComplexDerivTendstoEq3

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_851

variable {K : Type*} [Field K] [NumberField K]

private theorem aux_sym_2051 (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem norm_of_complex_lem (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (aux_sym_2051 d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem norm_sum_le_of_complex_lem_33 (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := norm_of_complex_lem d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (aux_sym_2051 d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem finrank_norm_le_lem_6 (c : aux_sym_851 K) (n : ℕ) :
    ‖c.aux_sym_184 n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.norm_le_lem_197 n).trans (aux_sym_193.finrank_le_lem_47 n)

theorem aux_sym_3772 (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.aux_sym_184 s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (norm_of_complex_lem _ _ (finrank_norm_le_lem_6 c) s hs)

theorem aux_sym_7053 (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    c.complexCoeffDef s = exp (LSeries (fun n ↦ c.aux_sym_184 n / (Real.log n : ℂ)) s) := by
  exact (aux_sym_193.complex_deriv_eq_of_sum_lem c.aux_eq_lem_186 (fun s hs ↦ c.aux_sym_3160 hs)
    (fun s hs ↦ c.aux_sym_3772 hs) c.aux_sym_6314 hs).1

theorem ne_zero_of_complex_lem_62 (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) : c.complexCoeffDef s ≠ 0 := by
  rw [aux_sym_7053 c hs]
  exact Complex.exp_ne_zero _

theorem deriv_eq_of_complex_lem_8 (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.complexCoeffDef s / c.complexCoeffDef s = LSeries c.aux_sym_184 s := by
  exact (aux_sym_193.complex_deriv_eq_of_sum_lem c.aux_eq_lem_186 (fun s hs ↦ c.aux_sym_3160 hs)
    (fun s hs ↦ c.aux_sym_3772 hs) c.aux_sym_6314 hs).2

theorem complex_deriv_lem_121 (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.complexCoeffDef s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.coeff_le_lem (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem finrank_norm_le_of_complex_lem (c : aux_sym_851 K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.aux_sym_184 s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact norm_sum_le_of_complex_lem_33 _ _ (finrank_norm_le_lem_6 c) s hs

end aux_sym_851

namespace aux_sym_193

variable {K : Type*} [Field K] [NumberField K]

private theorem eq_of_number_field_lem_57 (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (aux_sym_851.aux_sym_62 K).complexCoeffDef :=
  funext fun s ↦ (aux_sym_851.aux_sym_7032 s).symm

private theorem complex_eq_of_number_field_lem_3 (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (aux_sym_3132 K n : ℂ) = (aux_sym_851.aux_sym_62 K).aux_sym_184 n :=
  (aux_sym_851.aux_eq_lem_10192 n).symm

private theorem complex_eq_of_number_field_lem_4 (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (aux_sym_3132 K n : ℂ)) = (aux_sym_851.aux_sym_62 K).aux_sym_184 :=
  funext (complex_eq_of_number_field_lem_3 K)

theorem complex_lem_247 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (aux_sym_3132 K n : ℂ)) s := by
  rw [complex_eq_of_number_field_lem_4 K]
  exact (aux_sym_851.aux_sym_62 K).aux_sym_3772 hs

theorem complex_exp_eq_lem_7 {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (aux_sym_3132 K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [complex_eq_of_number_field_lem_3 K, eq_of_number_field_lem_57 K]
  exact (aux_sym_851.aux_sym_62 K).aux_sym_7053 hs

theorem ne_zero_of_complex_lem_42 {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [eq_of_number_field_lem_57 K]
  exact (aux_sym_851.aux_sym_62 K).ne_zero_of_complex_lem_62 hs

theorem complex_deriv_eq_lem_63 {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (aux_sym_3132 K n : ℂ)) s := by
  rw [eq_of_number_field_lem_57 K, complex_eq_of_number_field_lem_4 K]
  exact (aux_sym_851.aux_sym_62 K).deriv_eq_of_complex_lem_8 hs

theorem complex_deriv_lem_164 {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [eq_of_number_field_lem_57 K]
  exact (aux_sym_851.aux_sym_62 K).complex_deriv_lem_121 hs

theorem finrank_complex_le_lem_8 {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (aux_sym_3132 K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [complex_eq_of_number_field_lem_4 K]
  exact (aux_sym_851.aux_sym_62 K).finrank_norm_le_of_complex_lem hs

end aux_sym_193

end AuxNs288
