import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def combinatorics_graph_le_lem_16 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matrixMatrixDef_262 A.F t)) +
    A.B.tau_2 t S

def CoreArithmeticNs3466 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub ι) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow ι ∧ A.B.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) = A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ ∧
    (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t))

def CoreArithmeticNs3654 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.matrixMatrixPrimeDef ℓ (s * t) S + A.B.matrixMatrixPrimeDef ℓ t (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.matrixMatrixPrimeDef ℓ s (S.map (matrixMatrixDef_262 A.F t)) + A.B.matrixMatrixPrimeDef ℓ t S

def WittSubspaceNs236 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.matrixMatrixPrimeDef ℓ (q • t) S =
      A.B.matrixMatrixPrimeDef ℓ t S + ENNReal.ofReal (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 A.F t)))

def IsMatrixPrimeEqZeroPred : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.matrixMatrixPrimeDef ℓ t S = 0

def CoreArithmeticNs2648 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F t') (⊥ : A.M.Sub κ) → A.B.matrixMatrixPrimeDef ℓ t S =
        A.B.matrixMatrixPrimeDef ℓ t' S

def CoreArithmeticNs3008 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def CoreArithmeticNs3772 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    combinatorics_graph_le_lem_16 A S (s * t) + combinatorics_graph_le_lem_16 A (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      combinatorics_graph_le_lem_16 A S t + combinatorics_graph_le_lem_16 A (S.map (matrixMatrixDef_262 A.F t)) s

def CoreArithmeticNs2506 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    combinatorics_graph_le_lem_16 A S g ≤ ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q + matrixLogPrimeDef g

def MatrixLinearNs2576 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 X →
    combinatorics_graph_le_lem_16 A X (matrixDef_212 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def IsLogAbsNeZeroPred2 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toConvexMeasureNs210.ConvexMeasureNs104 K → q ≠ 0 →
    combinatorics_graph_le_lem_16 A K (q • matrixDef_774 κ ι) = ConvexMeasureNs826.matrixLinearDef_900 K * Real.log |(q : ℝ)|

def IsMatrixLePred14 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F t') (⊥ : A.M.Sub κ) → combinatorics_graph_le_lem_16 A S t = combinatorics_graph_le_lem_16 A S t'

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3654
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem matrix_linear_eq_lem_388 (A : ConvexMeasureReductionNs) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrixMatrixDef_262 A.F t) =
      S.map (matrixMatrixDef_262 A.F t) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F s) ⊥ := by
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]

end CoreArithmeticNs3654

open CoreArithmeticNs3654 in
theorem core_arithmetic_eq_lem_18278 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : CoreArithmeticNs3654 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (IsPolynomialRingsExistsPred102 A ℓ t S).2.2.2
  have hK : A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥ ⊓ (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t =
      (A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (s * t) ⊥).map t := by
    rw [← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.matrixMatrixPrimeDef ℓ (s * t) S = A.B.matrixMatrixPrimeDef ℓ s (S.map (matrixMatrixDef_262 A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t))).map s) (((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t).map s) := by
    rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact (A.B.pl ℓ).T.rel_add (CoreArithmeticNs170.Sub.matrix_le_lem_6 s hXY) (IsPolynomialRingsExistsPred102 A ℓ s (S.map (matrixMatrixDef_262 A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.core_arithmetic_eq_of_matrix_lem_782 s hXY
  rw [← (A.B.pl ℓ).T.prop_fld_2318 (_ ⊓ _), hK] at h₂
  have h₃ : A.B.matrixMatrixPrimeDef ℓ t (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥)
        ((A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (s * t) ⊥).map t) := by
    rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, matrix_linear_eq_lem_388, (IsPolynomialRingsExistsPred102 A ℓ s (S.map (matrixMatrixDef_262 A.F t))).2.2.1,
        (IsPolynomialRingsExistsPred102 A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace WittSubspaceNs236
variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem witt_subspace_eq_of_matrix_lem_128 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (det_exists_lem_30 : A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) = A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ tensorLiouvilleDef_10 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower ϑ ((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 A.F t))) := by
  have e := CoreArithmeticNs1216.core_arithmetic_eq_of_matrix_lem_202 t (A.B.prop_fld_224 ℓ S).1 (det_exists_lem_30 ▸ (A.B.prop_fld_224 ℓ _).1) h
  rw [← det_exists_lem_30, (A.B.prop_fld_224 ℓ S).2, (A.B.prop_fld_224 ℓ _).2, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _)) (mul_nonneg h (ConvexMeasureNs826.matrix_le_lem_220 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end WittSubspaceNs236

theorem witt_subspace_eq_lem_2486 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : WittSubspaceNs236 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matrixMatrixDef_262 A.F (q • t) = (q : A.F) • matrixMatrixDef_262 A.F t := by
    ext
    simp [matrixMatrixDef_262]
  have hC := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_mem_fld_2 t _ (A.B.prop_fld_224 ℓ S).1.1
  have e' : (A.B.IsPolynomialRingsExistsPred102 ℓ S).map (q • t) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (padicValInt ℓ q) ((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t) := by
    rw [← A.B.coeffAbsSumDef ℓ _ hC q hq, Sub.matrix_eq_lem_46, Matrix.smul_mul, Matrix.one_mul]
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, e, matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit,
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (core_arithmetic_le_lem_4274 q t _) (IsPolynomialRingsExistsPred102 A ℓ t S).2.2.2, e',
    WittSubspaceNs236.witt_subspace_eq_of_matrix_lem_128 A ℓ t S (IsPolynomialRingsExistsPred102 A ℓ t S).2.2.1 (Nat.cast_nonneg _), CoreArithmeticNs2482.matrixMatrixPrimeDef]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem core_arithmetic_eq_lem_18134 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : IsMatrixPrimeEqZeroPred := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrixMatrixDef_262 A.F t * matrixMatrixDef_262 A.F s = matrixMatrixDef_262 A.F (1 - t * s) := by
    ext i j
    simp [matrixMatrixDef_262, Matrix.mul_apply, Matrix.one_apply]
  have h_step_hyp_6472 : S.map (matrixMatrixDef_262 A.F t) = (⊤ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F s)) ⊓ Sub.tensorLiouvilleDef_10
      (matrixMatrixDef_262 A.F (1 - t * s)) ⊥ := by
    rw [core_arithmetic_eq_of_matrix_lem_616 hc, top_inf_eq, inf_comm, e]
  have h_step_hyp_40868 : A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) ≤ (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t := by
    rw [h_step_hyp_6472, (IsPolynomialRingsExistsPred102 A ℓ (1 - t * s) _).2.2.1, A.B.core_arithmetic_eq_of_matrix_prime_lem_12, core_arithmetic_eq_of_matrix_lem_616 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 h_step_hyp_40868

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2648

theorem core_arithmetic_eq_of_matrix_lem_658 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matrixMatrixDef_262 R (t - t') = matrixMatrixDef_262 R t - matrixMatrixDef_262 R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem core_arithmetic_le_of_matrix_prime_lem (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F t') (⊥ : A.M.Sub κ)) :
    A.B.IsPolynomialRingsExistsPred102 ℓ S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t - t') ⊥ := by
  rw [← core_arithmetic_eq_of_matrix_lem_658] at h
  have det_exists_lem_30 := (IsPolynomialRingsExistsPred102 A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at det_exists_lem_30
  rw [det_exists_lem_30]
  exact inf_le_right

end CoreArithmeticNs2648

theorem core_arithmetic_eq_lem_11914 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : CoreArithmeticNs2648 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, CoreArithmeticNs2482.matrixMatrixPrimeDef, CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem h,
    CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem (CoreArithmeticNs2648.core_arithmetic_le_of_matrix_prime_lem IsPolynomialRingsExistsPred102 A ℓ h)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs3008

variable (A : ConvexMeasureReductionNs)

private theorem core_arithmetic_eq_lem_12282 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    matrixDef_274 A.F e * matrixDef_274 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [matrixDef_274, Ne.symm hk])
    (by simp)]
  simp [matrixDef_274, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_lem_484 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_58 (matrixDef_274 A.F e), A.dg.reindex e ⊥ (CoreArithmeticNs170.ConvexMeasureNs104.bot ι)]

theorem core_arithmetic_eq_lem_20014 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (core_arithmetic_eq_lem_12282 A e), A.dg.reindex e ⊤ (CoreArithmeticNs170.ConvexMeasureNs104.top ι)]

theorem core_arithmetic_eq_lem_3444 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← CoreArithmeticNs170.Sub.abs_eq_zero_lem_34, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot ι) (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.matrix_linear_eq_zero_lem_1686
  rw [unit, add_zero]

theorem core_arithmetic_eq_lem_3400 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_12710, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.top ι) (CoreArithmeticNs170.ConvexMeasureNs104.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.matrix_log_prime_eq_zero_lem
  rw [unit, add_zero]

theorem core_arithmetic_eq_zero_lem_528 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← core_arithmetic_eq_lem_3444, core_arithmetic_eq_lem_484 A (Equiv.emptySum (Fin 0) Unit), ← core_arithmetic_eq_lem_3400,
      core_arithmetic_eq_lem_20014 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.matrix_linear_eq_zero_lem_1686, A.matrix_log_prime_eq_zero_lem⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← core_arithmetic_eq_lem_484 A e, core_arithmetic_eq_lem_3444, ← core_arithmetic_eq_lem_20014 A e, core_arithmetic_eq_lem_3400]
    exact ih

end CoreArithmeticNs3008

theorem core_arithmetic_eq_lem_13562 : CoreArithmeticNs3008 := fun A ι _ => by
  rw [CoreArithmeticNs3008.core_arithmetic_eq_lem_484 A (Fintype.equivFin ι),
      CoreArithmeticNs3008.core_arithmetic_eq_lem_20014 A (Fintype.equivFin ι)]
  exact CoreArithmeticNs3008.core_arithmetic_eq_zero_lem_528 A _

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3772

variable {A : ConvexMeasureReductionNs} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 A.F (s * t) =
    matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem matrix_linear_eq_of_matrix_lem_934 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ) := by
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, inf_assoc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq]

theorem core_arithmetic_eq_of_matrix_lem_170 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrixMatrixDef_262 A.F t) =
      S.map (matrixMatrixDef_262 A.F t) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F s) (⊥ : A.M.Sub μ) := by
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]

theorem core_arithmetic_eq_of_matrix_lem_4 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matrixMatrixDef_262 A.F (s * t)) = (S.map (matrixMatrixDef_262 A.F t)).map (matrixMatrixDef_262 A.F s) := by
  rw [matrix_eq_lem_312, CoreArithmeticNs170.Sub.matrix_eq_lem_46]

theorem core_arithmetic_eq_of_matrix_lem_124 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.logPrimeSumDef_10 t S ≠ ∞) :
    A.B.tau_2 t S = (A.B.logPrimeSumDef_10 t S).toReal := by
  rw [CoreArithmeticNs2482.logPrimeSumDef_10, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), CoreArithmeticNs2482.tau_2]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem abs_exists_lem_250 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) (hS' : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.tau_2 t S + A.B.tau_2 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.matrixMatrixPrimeDef ℓ t S + A.B.matrixMatrixPrimeDef ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [core_arithmetic_eq_of_matrix_lem_124 h, core_arithmetic_eq_of_matrix_lem_124 h', ← ENNReal.toReal_add h h', CoreArithmeticNs2482.logPrimeSumDef_10, CoreArithmeticNs2482.logPrimeSumDef_10,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem witt_subspace_eq_of_matrix_lem_78 (mul : CoreArithmeticNs3654) {S : A.M.Sub ι} (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.tau_2 (s * t) S + A.B.tau_2 t (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.tau_2 s (S.map (matrixMatrixDef_262 A.F t)) + A.B.tau_2 t S := by
  have hK : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf hS (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot μ))
  rw [abs_exists_lem_250 hS hK, abs_exists_lem_250 (CoreArithmeticNs170.ConvexMeasureNs104.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end CoreArithmeticNs3772

theorem core_arithmetic_eq_lem_7286 (mul : CoreArithmeticNs3654) : CoreArithmeticNs3772 := by
  intro A ι κ μ _ _ _ s t S hS
  have := CoreArithmeticNs3772.witt_subspace_eq_of_matrix_lem_78 mul hS s t
  simp only [combinatorics_graph_le_lem_16, CoreArithmeticNs3772.matrix_linear_eq_of_matrix_lem_934, CoreArithmeticNs3772.core_arithmetic_eq_of_matrix_lem_170, CoreArithmeticNs3772.core_arithmetic_eq_of_matrix_lem_4]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_14814 : CoreArithmeticNs2648 → IsMatrixLePred14 := by
  intro congr A ι κ _ _ t t' S h
  have h_eq_hyp_2368 : A.B.tau_2 t S = A.B.tau_2 t' S := by
    unfold CoreArithmeticNs2482.tau_2
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold combinatorics_graph_le_lem_16
  rw [CombinatoricsGraphNs838.matrix_eq_lem_1124 h, CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem h, h_eq_hyp_2368]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end
