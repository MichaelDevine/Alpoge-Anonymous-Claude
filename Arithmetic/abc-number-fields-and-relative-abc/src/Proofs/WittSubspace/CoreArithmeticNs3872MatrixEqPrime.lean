import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134Part2

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace CoreArithmeticNs2180

theorem matrix_eq_of_prime_lem_4 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ U') := by
  have cast : matrixMatrixDef_262 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [CoreArithmeticNs2482.matrixMatrixPrimeDef, cast, A.B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_ne_lem_10 (A : ConvexMeasureReductionNs) {U U' : A.M.Sub Unit} (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') :
    A.B.logPrimeSumDef_10 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.convex_measure_eq_lem_4092 U') ≠ ∞ :=
  A.dg.summable _ _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hU hU')

theorem core_arithmetic_ne_of_log_prime_lem {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem log_prime_eq_lem {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end CoreArithmeticNs2180

open CoreArithmeticNs2180 in
theorem core_arithmetic_eq_lem_584 : CoreArithmeticNs2180 := by
  intro A U U' hU hU'
  have h := matrix_ne_lem_10 A hU hU'
  simp only [CoreArithmeticNs2482.logPrimeSumDef_10, matrix_eq_of_prime_lem_4] at h
  exact ⟨core_arithmetic_ne_of_log_prime_lem h, log_prime_eq_lem h⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

theorem core_arithmetic_eq_lem_4532 (h : CoreArithmeticNs2180) : IsLogPrimeSumLePred16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold CoreArithmeticNs2482.logPrimeDef_2 CoreArithmeticNs2482.logPrimeSumDef
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville

namespace WittSubspaceNs916

theorem witt_subspace_eq_lem_1120 {T : Closed2} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.matrix_linear_eq_lem_12718 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.matrix_linear_eq_lem_12718 Y W,
    sup_comm X W, T.core_arithmetic_le_lem_3660 (le_sup_right : W ≤ Y ⊔ W) X]

end WittSubspaceNs916

theorem witt_subspace_le_lem_248 : WittSubspaceNs916 := by
  intro A ℓ a U U' ha
  have hY : A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U := (A.B.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_left
  have hY' : A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U' := (A.B.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_right
  have split := WittSubspaceNs916.witt_subspace_eq_lem_1120 hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o)
  rw [A.B.prime_ne_zero_fld ℓ a U ha, A.B.prime_ne_zero_fld ℓ a _ ha] at split
  have finite : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U)
      (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (ConvexMeasureNs826.matrix_le_lem_220 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (ConvexMeasureNs826.matrix_le_lem_220 _))] at real
  calc A.B.IsCoreArithmeticNePred24 ℓ a U U'
      ≤ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U)
          (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_3936 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ConvexMeasureNs2062.rel U U' := by
        rw [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, mul_sub]
        linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace CoreArithmeticNs1270

theorem core_arithmetic_le_lem_1334 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem matrix_ne_of_prime_lem {A₀ : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] (B : CoreArithmeticNs2482 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U) (B.IsPolynomialRingsExistsPred102 ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right)
  rw [B.prime_ne_zero_fld ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end CoreArithmeticNs1270

open CoreArithmeticNs1270 in
theorem core_arithmetic_eq_lem_25364 : CoreArithmeticNs2180 → CoreArithmeticNs1270 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold CoreArithmeticNs2482.IsCoreArithmeticNePred24 CoreArithmeticNs2482.matrixPrimeDef_8
  exact core_arithmetic_le_lem_1334 (CoreArithmeticNs3746.core_arithmetic_le_lem_5900 _ _ _ _)
    (matrix_ne_of_prime_lem A.B ℓ ha U V) (matrix_ne_of_prime_lem A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs770
variable {T : Closed2}

theorem core_arithmetic_le_lem_3182 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.convex_measure_le_lem_2974 X (X ⊓ Y') _).trans ?_
  rw [T.prop_fld_2318, add_comm]
  exact add_le_add (T.convex_measure_le_lem_3536 X Y Y') le_rfl

theorem core_arithmetic_le_lem_880 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (matrix_linear_exists_of_matrix_lem_30 : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.core_arithmetic_eq_lem_17832 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.matrix_linear_eq_lem_12718, T.matrix_linear_eq_lem_12718, ← sup_sup_distrib_right, T.matrix_linear_eq_lem_12718,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.matrix_linear_eq_lem_12718, ← matrix_linear_exists_of_matrix_lem_30, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.convex_measure_le_lem_2076 le W)
  have det_eq_lem_342 := T.convex_measure_le_lem_2974 B (S ⊔ S') W
  rw [key, add_comm] at det_eq_lem_342
  exact (ENNReal.add_le_add_iff_right fin).1 det_eq_lem_342

end WittSubspaceNs770

open WittSubspaceNs770 in
theorem witt_subspace_eq_lem_2000 (hb : IsPrimeEqPred134) (h : CoreArithmeticNs2180) : WittSubspaceNs770 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.prime_ne_zero_fld ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * ConvexMeasureNs826.matrixLinearDef_900 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ConvexMeasureNs826.matrix_le_lem_220 S)
  have matrix_linear_exists_of_matrix_lem_30 : (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ A.B.IsPolynomialRingsExistsPred102 ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, ConvexMeasureNs826.convex_measure_eq_lem_6674]
  have val_fld_4778 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.convex_measure_le_lem_3936 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.convex_measure_le_lem_2974 (A.B.IsPolynomialRingsExistsPred102 ℓ V)
      ((A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (core_arithmetic_le_lem_3182 _ _ _) (core_arithmetic_le_lem_880 ((A.B.IsPolynomialRingsExistsPred102 ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) matrix_linear_exists_of_matrix_lem_30)))
  rw [← hb A ℓ U U'] at bound
  unfold CoreArithmeticNs2482.IsCoreArithmeticNePred24 CoreArithmeticNs2482.matrixPrimeDef_8
  rw [← ENNReal.toReal_add (val_fld_4778 _ _) (val_fld_4778 _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨val_fld_4778 _ _, val_fld_4778 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨val_fld_4778 _ _, val_fld_4778 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville Arithmetic2.AllDegreesForm

namespace WittSubspaceNs1124

private theorem witt_subspace_eq_lem_1120 {T : Closed2} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.matrix_linear_eq_lem_12718 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.matrix_linear_eq_lem_12718, sup_comm B,
    T.core_arithmetic_le_lem_3660 le_sup_right]

private theorem witt_subspace_le_lem_504 {T : Closed2} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := witt_subspace_eq_lem_1120 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.convex_measure_eq_zero_lem_766 le_sup_left
  simpa only [zero, add_zero] using CoreArithmeticNs3746.core_arithmetic_le_lem_5900 B S S' (S' ⊔ W)

end WittSubspaceNs1124

open WittSubspaceNs1124 in
theorem witt_subspace_eq_lem_1974 (h : CoreArithmeticNs2180) : WittSubspaceNs1124 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.IsPolynomialRingsExistsPred102 ℓ U' ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') := (A.B.IsPolynomialRingsExistsPred102 ℓ).monotone le_sup_right
  have h_le_hyp_8670 : A.B.IsPolynomialRingsExistsPred102 ℓ U ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') := (A.B.IsPolynomialRingsExistsPred102 ℓ).monotone le_sup_left
  have key := witt_subspace_le_lem_504 (S := A.B.IsPolynomialRingsExistsPred102 ℓ U) le hc (ConvexMeasureNs826.matrix_le_lem_220 U')
      (A.B.prime_ne_zero_fld ℓ a (U ⊔ U') ha)
    (A.B.prime_ne_zero_fld ℓ a U' ha)
  have h_step_hyp_15744 : T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_step_hyp_5468 : T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (A.B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.convex_measure_le_lem_2076 h_le_hyp_8670 _).trans (T.convex_measure_le_lem_3936 _ le_sup_right))
    exact (A.B.prime_ne_zero_fld ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_step_hyp_5468, h_step_hyp_15744⟩),
    ENNReal.toReal_add h_step_hyp_5468 h_step_hyp_15744] at key
  rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  exact key

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm

namespace WittSubspaceNs214

theorem padic_val_log_sum_mem_lem_4 (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padic_val_log_ne_zero_lem (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem log_le_lem_1218 {z : ℤ} (hz : z ≠ 0) : artinGaloisDef z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [artinGaloisDef, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end WittSubspaceNs214

open WittSubspaceNs214 in
theorem primeSpectrumIdealNormIdealDef_10 : WittSubspaceNs214 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have diff_on_diff_exists_lem_8 : logNorm a = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [logNorm, log_le_lem_1218 hz, padic_val_log_sum_mem_lem_4, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padic_val_log_ne_zero_lem, mul_div_assoc]
  refine ⟨diff_on_diff_exists_lem_8, ?_⟩
  rw [padicValFinrankLogDef, diff_on_diff_exists_lem_8]
  by_cases hq : q ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have core_arithmetic_eq_lem_15176 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padic_val_log_ne_zero_lem]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, core_arithmetic_eq_lem_15176]
    simp

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace WittSubspaceNs522

theorem witt_subspace_le_lem {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end WittSubspaceNs522

open WittSubspaceNs522 in
theorem witt_subspace_eq_lem_2998 : WittSubspaceNs522 := by
  intro le val_fld_3284 A q a U U' ha
  have hsum := (val_fld_3284 A.F q a ha).1
  have hrel : 0 ≤ ConvexMeasureNs2062.rel U U' := ConvexMeasureNs2062.convex_measure_le_lem_3808 U U'
  refine ⟨?_, ?_⟩
  · unfold CoreArithmeticNs2482.logPrimeSumDef_12
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold CoreArithmeticNs2482.logPrimeSumDef_12
    calc _ ≤ ∑ ℓ ∈ (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                ConvexMeasureNs2062.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (witt_subspace_le_lem ℓ a) hrel)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872

end

end
