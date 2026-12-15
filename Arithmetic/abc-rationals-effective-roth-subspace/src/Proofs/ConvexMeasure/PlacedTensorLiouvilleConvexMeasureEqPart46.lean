module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem convex_measure_eq_of_matrix_lem_78 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : matrixMatrixDef_262 R s * matrixMatrixDef_262 R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem matrix_linear_eq_lem_12564 {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : matrixMatrixDef_262 R (matrixDef_274 ℤ e) = matrixDef_274 R e := by
  ext k i
  simp [matrixDef_274]

theorem matrix_eq_lem_1680 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : matrixDef_274 ℤ e.symm * matrixDef_274 ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [matrixDef_274, hk.symm]) (by simp)]
  simp [matrixDef_274, Matrix.one_apply, eq_comm]

theorem CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92 (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (CoreArithmeticNs170.Sub.matrix_eq_lem _)

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem convex_measure_eq_of_matrix_lem_22 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    card_eq_lem_12 t S = ⊥ := by
  rw [card_eq_lem_12, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (convex_measure_eq_of_matrix_lem_78 ℚ h), inf_bot_eq]

theorem prime_eq_zero_lem_42 (n : A.X ℓ) : A.primePrimeDef_26 ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [primePrimeDef_26, matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem {n : A.X ℓ} (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) : A.primePrimeDef_26 ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [primePrimeDef_26, core_arithmetic_eq_lem_14748, Closed2.card_mem_lem_6 n.pt.2, ← Place.convex_measure_eq_lem_7024, hn, mul_zero]

theorem convex_measure_eq_lem_7556 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.primePrimeDef_26 ℓ (matrix_linear_prop_lem_1388 S S') n = A.primePrimeDef_26 ℓ S n + A.primePrimeDef_26 ℓ S' n := by
  rw [primePrimeDef_26, matrix_linear_prop_lem_1388, A.prop_fld_1888, Closed2.convex_measure_eq_lem_2962 (A.prop_fld_224 ℓ S).1 (A.prop_fld_224 ℓ S').1 n.pt.2, primePrimeDef_26, primePrimeDef_26]

theorem convex_measure_eq_of_matrix_lem_8 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.primePrimeDef_26 ℓ (IsAbsExistsPred156 t S) n = A.primePrimeDef_26 ℓ S n := by
  rw [primePrimeDef_26, witt_subspace_eq_of_matrix_lem_20 ℓ h, Closed2.convex_measure_eq_of_matrix_lem_16 h (A.prop_fld_224 ℓ S).1 n.pt.2, primePrimeDef_26]

theorem sum_eq_lem_648 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.primePrimeDef_26 ℓ (combinatoricsGraphDef_24 e S) n = A.primePrimeDef_26 ℓ S n := by
  classical
  rw [← convex_measure_eq_of_matrix_lem_8 ℓ (matrix_eq_lem_1680 e) S n, IsAbsExistsPred156, matrix_linear_eq_lem_12564]

theorem sum_eq_lem_1120 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.primePrimeDef_26 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) n = ∑ j, A.primePrimeDef_26 ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.primePrimeDef_26 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) n = ∑ j, A.primePrimeDef_26 ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := sum_eq_lem_648 ℓ e (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e)) n
    rw [MatrixLinearNs2678.matrix_linear_eq_lem_11688, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [MatrixLinearNs2678.matrix_linear_eq_lem_11300 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) ⊥, prime_eq_zero_lem_42, Fintype.sum_empty]
  · have h := sum_eq_lem_648 ℓ (Equiv.optionEquivSumPUnit α) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [MatrixLinearNs2678.matrix_linear_eq_lem_11688, e, MatrixLinearNs2678.matrix_linear_eq_lem_8098, MatrixLinearNs2678.matrix_linear_eq_lem_11104, convex_measure_eq_lem_7556, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem integral_eq_of_prime_lem_2 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.primePrimeDef_26 ℓ (y.step a) n := by
  simp only [(A.pl ℓ).integral_eq_lem_404 y hy n hn, primePrimeDef_26, A.prop_fld_2220]

theorem matrix_eq_of_prime_lem_4 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.IsPolynomialRingsExistsPred102 ℓ S') := by
  have cast : matrixMatrixDef_262 ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [matrixMatrixPrimeDef, matrix_linear_prop_lem_1388, cast, A.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem convex_measure_le_lem_3290 (d : ConvexMeasureNs62 A) {S S' : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (n : A.X ℓ) :
    A.primePrimeDef_26 ℓ S n + A.primePrimeDef_26 ℓ S' n - A.matrixPrimeDef_8 ℓ S S' ≤ A.primePrimeDef_26 ℓ (S ⊔ S') n + A.primePrimeDef_26 ℓ (S ⊓ S') n := by
  classical
  have fin := log_ne_zero_of_matrix_lem ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (convex_measure_eq_lem_7706 hS hS'))
  rw [matrix_eq_of_prime_lem_4] at fin
  simp only [primePrimeDef_26, matrix_eq_lem_1782]
  exact Closed2.convex_measure_le_lem_3402 (A.prop_fld_224 ℓ S).1 (A.prop_fld_224 ℓ S').1 (A.prop_fld_224 ℓ _).1 ((A.IsPolynomialRingsExistsPred102 ℓ).mono.le_map_sup S S') fin n.pt.2

theorem convex_measure_le_of_prime_lem_32 (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.IsPolynomialRingsExistsPred102 P (s.sup S)) (s.sup fun j => A.IsPolynomialRingsExistsPred102 P (S j)) := by
  have h := (A.convex_measure_le_of_matrix_lem_34 P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      matrixMatrixDef_262 R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [matrix_linear_eq_of_prime_lem_100, witt_subspace_eq_lem_1292, cast, cast, CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.IsPolynomialRingsExistsPred102 P (S j)] using h

theorem abs_sum_integral_mem_lem_2 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 (A.primeDef_126 P y) δ R :=
  hy.convex_measure_prop_lem_10 _ _ _

end MatrixLinearNs110

namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ}
include d

theorem convex_measure_le_of_prime_lem_4 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (P : Nat.Primes) (i : ℤ) :
    ConvexMeasureNs2062.rel ((A.primeDef_126 P (y ⊞₂ z)).step (i * δ)) ((A.primeDef_126 P y ⊞₂ A.primeDef_126 P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.IsPolynomialRingsExistsPred102 P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.IsPolynomialRingsExistsPred102 P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.convex_measure_ne_of_prime_lem hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P i
  rw [convex_measure_eq_lem_2754, (abs_sum_integral_mem_lem_2 P hy).convex_measure_prop_lem_1492 hδ (abs_sum_integral_mem_lem_2 P hz)]
  rw [hy.convex_measure_prop_lem_1492 hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [ConvexMeasureNs2062.rel, inf_eq_right.2 low, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 low]
  exact ENNReal.toReal_mono fin (convex_measure_le_of_prime_lem_32 P s S)

theorem abs_integral_le_of_prime_lem (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂FilteredRingGrading.complex_analytic_eq_lem_698 (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ≤ 2 * A.suppSumDef P y z := by
  have hw := abs_sum_integral_mem_lem_2 P ((hy.abs_lt_lem_430 hδ).box hδ (hz.abs_lt_lem_430 hδ))
  have hw' := (abs_sum_integral_mem_lem_2 P (hy.abs_lt_lem_430 hδ)).box hδ (abs_sum_integral_mem_lem_2 P (hz.abs_lt_lem_430 hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [FilteredRingGrading.abs_integral_eq_lem_4 (by simp only [convex_measure_eq_lem_1674, FilteredRingGrading.convex_measure_eq_lem_1062]), sum_mem_lem_1862 P hδ hy hz,
    sum_integral_mem_lem_2 hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hw'.computable_exists_lem_38.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.convex_measure_le_of_prime_lem_4 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P i

end ConvexMeasureNs62
end PlacedTensorLiouville
