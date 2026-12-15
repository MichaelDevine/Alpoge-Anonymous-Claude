import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZeroPart2

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

def IsPrimeEqPred134 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') =
      A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ A.B.IsPolynomialRingsExistsPred102 ℓ U'

def CoreArithmeticNs2180 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    (∀ ℓ : Nat.Primes, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U'

def IsLogPrimeSumLePred16 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.ConvexMeasureNs104 U →
      A.ConvexMeasureNs104 U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' ≤ A.B.logPrimeDef_2 q U U'

def WittSubspaceNs916 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.IsCoreArithmeticNePred24 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        ConvexMeasureNs2062.rel U U'

def CoreArithmeticNs1270 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.IsCoreArithmeticNePred24 ℓ a (U ⊔ U') V ≤ A.B.IsCoreArithmeticNePred24 ℓ a U V + A.B.IsCoreArithmeticNePred24 ℓ a U' V + A.B.matrixPrimeDef_8 ℓ U U'

def WittSubspaceNs770 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.IsCoreArithmeticNePred24 ℓ a V (U ⊓ U') ≤ A.B.IsCoreArithmeticNePred24 ℓ a V U + A.B.IsCoreArithmeticNePred24 ℓ a V U' + A.B.matrixPrimeDef_8 ℓ U U'

def WittSubspaceNs1124 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ConvexMeasureNs2062.rel U U' ≤
      A.B.IsCoreArithmeticNePred24 ℓ a U U' + A.B.matrixPrimeDef_8 ℓ U U'

def WittSubspaceNs214 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    logNorm a = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    padicValFinrankLogDef q a = ∑ ℓ ∈ (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def WittSubspaceNs522 : Prop := WittSubspaceNs916 → WittSubspaceNs214 → IsPrimeNeZeroPred24

def CoreArithmeticNs2254 : Prop := CoreArithmeticNs1270 → WittSubspaceNs770 → WittSubspaceNs1124 → WittSubspaceNs214 → IsLogPrimeSumLePred16 →
    IsPrimeNeZeroPred42

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open Arithmetic2.AllDegreesForm.CoreArithmeticNs134

theorem core_arithmetic_eq_lem_2756 (assemble : WittSubspaceNs522) (le : WittSubspaceNs916) (val_fld_3284 : WittSubspaceNs214) :
    IsPrimeNeZeroPred24 :=
  assemble le val_fld_3284

theorem core_arithmetic_prop_lem_1080 (assemble : CoreArithmeticNs2254) (core_arithmetic_eq_lem_17958 : IsPrimeEqPred134) (summable : CoreArithmeticNs2180)
    (h_step_hyp_30310 : CoreArithmeticNs2180 → IsLogPrimeSumLePred16) (sup : CoreArithmeticNs2180 → CoreArithmeticNs1270)
    (inf : IsPrimeEqPred134 → CoreArithmeticNs2180 → WittSubspaceNs770) (lower : CoreArithmeticNs2180 → WittSubspaceNs1124)
    (val_fld_3284 : WittSubspaceNs214) :
    IsPrimeNeZeroPred42 :=
  assemble (sup summable) (inf core_arithmetic_eq_lem_17958 summable) (lower summable) val_fld_3284 (h_step_hyp_30310 summable)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_17958 : IsPrimeEqPred134 := by
  intro A ℓ U U'
  have h := A.B.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matrixMatrixDef_262 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using h

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace CoreArithmeticNs2254

theorem log_sum_le_of_prime_lem_46 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end CoreArithmeticNs2254

open CoreArithmeticNs2254 in
theorem core_arithmetic_eq_lem_21178 : CoreArithmeticNs2254 := by
  intro sup inf lower val_fld_3284 h_step_hyp_30310 A q a U U' V ha hU hU'
  classical
  set s := (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_step_hyp_30310 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.logPrimeSumDef_12 q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a W W' :=
      fun W W' => by
    simp only [CoreArithmeticNs2482.logPrimeSumDef_12, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_of_prime_lem_46 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_of_prime_lem_46 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_eq_hyp_5212 := (val_fld_3284 A.F q a ha).2
    have key : padicValFinrankLogDef q a * ConvexMeasureNs2062.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.IsCoreArithmeticNePred24 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' := by
      rw [h_eq_hyp_5212, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end
