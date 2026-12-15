module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart4
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem convex_measure_eq_of_matrix_lem_78 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : matrixMatrixDef_262 R s * matrixMatrixDef_262 R t = 1 := by
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem matrix_linear_eq_lem_12564 {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : matrixMatrixDef_262 R (matrixDef_274 ℤ e) = matrixDef_274 R e := by
  ext k i; by_cases h : e i = k <;> simp [matrixMatrixDef_262, matrixDef_274, h]

theorem matrix_eq_lem_1680 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : matrixDef_274 ℤ e.symm * matrixDef_274 ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [matrixDef_274, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [matrixDef_274, Matrix.one_apply, hij, eq_comm]

theorem CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 fun v core_arithmetic_eq_lem_15176 => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show arithmeticAction M.W _ v ∈ (Finset.univ.sup U).1
    rw [show arithmeticAction M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Finset.sum_apply], CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 core_arithmetic_eq_lem_15176 j)
  · refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨fun p => if p.2 = j then w p.1 else 0, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type]

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem convex_measure_eq_of_matrix_lem_22 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    card_eq_lem_12 t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← core_arithmetic_eq_lem_24950, convex_measure_eq_of_matrix_lem_78 ℚ h, core_arithmetic_eq_lem_248] using
    congrArg (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem prime_eq_zero_lem_42 (n : A.X ℓ) : A.primePrimeDef_26 ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [MatrixLinearNs110.primePrimeDef_26, matrix_eq_lem_1346]; exact (A.pl ℓ).T.card_abs_eq_zero_lem_12 n.pt.2

theorem witt_subspace_eq_zero_of_prime_lem {n : A.X ℓ} (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) : A.primePrimeDef_26 ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [primePrimeDef_26, core_arithmetic_eq_lem_14748, (A.pl ℓ).T.card_mem_lem_6 n.pt.2, show (A.pl ℓ).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 from hn, mul_zero]

theorem convex_measure_eq_lem_7556 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.primePrimeDef_26 ℓ (matrix_linear_prop_lem_1388 S S') n = A.primePrimeDef_26 ℓ S n + A.primePrimeDef_26 ℓ S' n := by
  rw [primePrimeDef_26, primePrimeDef_26, primePrimeDef_26, matrix_linear_prop_lem_1388, A.prop_fld_1888]; exact Closed2.convex_measure_eq_lem_2962 (A.prop_fld_224 ℓ S).1 (A.prop_fld_224 ℓ S').1 n.pt.2

theorem convex_measure_eq_of_matrix_lem_8 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.primePrimeDef_26 ℓ (IsAbsExistsPred156 t S) n = A.primePrimeDef_26 ℓ S n := by
  rw [primePrimeDef_26, primePrimeDef_26, witt_subspace_eq_of_matrix_lem_20 ℓ h]; exact Closed2.convex_measure_eq_of_matrix_lem_16 h (A.prop_fld_224 ℓ S).1 n.pt.2

theorem sum_eq_lem_648 (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.primePrimeDef_26 ℓ (combinatoricsGraphDef_24 e S) n = A.primePrimeDef_26 ℓ S n := by
  classical
  rw [combinatoricsGraphDef_24, ← matrix_linear_eq_lem_12564]; exact convex_measure_eq_of_matrix_lem_8 ℓ (matrix_eq_lem_1680 e) S n

theorem sum_eq_lem_1120 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.primePrimeDef_26 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) n = ∑ j, A.primePrimeDef_26 ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.primePrimeDef_26 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) n = ∑ j, A.primePrimeDef_26 ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = combinatoricsGraphDef_24 e (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e)) by rw [MatrixLinearNs2678.matrix_linear_eq_lem_11688]; congr 1; funext b; simp, sum_eq_lem_648, ih]
    exact e.sum_comp (fun b => A.primePrimeDef_26 ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), MatrixLinearNs2678.matrix_linear_eq_lem_10586, prime_eq_zero_lem_42]; simp
  · intro α _ ih U
    rw [show ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = combinatoricsGraphDef_24 (Equiv.optionEquivSumPUnit α).symm (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (Sum.elim (U ∘ some) fun _ => U none))
      by rw [MatrixLinearNs2678.matrix_linear_eq_lem_11688]; congr 1; funext o; cases o <;> rfl, sum_eq_lem_648, MatrixLinearNs2678.matrix_linear_eq_lem_8098, convex_measure_eq_lem_7556, ih,
      MatrixLinearNs2678.matrix_linear_eq_lem_11104, Fintype.sum_option, add_comm]
    rfl

theorem integral_eq_of_prime_lem_2 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.primePrimeDef_26 ℓ (y.step a) n := by
  rw [(A.pl ℓ).integral_eq_lem_404 y hy n hn]; simp only [MatrixLinearNs110.primePrimeDef_26, A.prop_fld_2220]

theorem matrix_eq_of_prime_lem_4 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.IsPolynomialRingsExistsPred102 ℓ S') := by
  simp [matrixMatrixPrimeDef, matrixMatrixDef_262, Matrix.fromCols_map, Matrix.map_one, CoreArithmeticNs170.Sub.matrix_eq_lem_624, A.prop_fld_1888]

theorem convex_measure_le_lem_3290 (d : ConvexMeasureNs62 A) {S S' : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (n : A.X ℓ) :
    A.primePrimeDef_26 ℓ S n + A.primePrimeDef_26 ℓ S' n - A.matrixPrimeDef_8 ℓ S S' ≤ A.primePrimeDef_26 ℓ (S ⊔ S') n + A.primePrimeDef_26 ℓ (S ⊓ S') n := by
  classical
  simpa only [MatrixLinearNs110.primePrimeDef_26, matrixPrimeDef_8, matrix_eq_lem_1782] using (A.pl ℓ).T.convex_measure_le_lem_3402 (A.prop_fld_224 ℓ S).1 (A.prop_fld_224 ℓ S').1
    (A.prop_fld_224 ℓ (S ⊔ S')).1 (sup_le ((A.IsPolynomialRingsExistsPred102 ℓ).monotone le_sup_left) ((A.IsPolynomialRingsExistsPred102 ℓ).monotone le_sup_right))
    (by rw [← matrix_eq_of_prime_lem_4]; exact log_ne_zero_of_matrix_lem ℓ (d.summable _ _ (convex_measure_eq_lem_7706 hS hS'))) n.pt.2

theorem convex_measure_le_of_prime_lem_32 (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.IsPolynomialRingsExistsPred102 P (s.sup S)) (s.sup fun j => A.IsPolynomialRingsExistsPred102 P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], matrixMatrixDef_262 K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [matrixMatrixDef_262]
  have key := (A.convex_measure_le_of_matrix_lem_34 P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : s => S j)).2
  rw [c, c, matrix_linear_eq_of_prime_lem_100, witt_subspace_eq_lem_1292, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem abs_sum_integral_mem_lem_2 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 (A.primeDef_126 P y) δ R :=
  ⟨fun a => by simp only [convex_measure_eq_lem_2754, hy.1 a], by rw [convex_measure_eq_lem_2754, hy.2.1, witt_subspace_eq_lem_2762],
    fun a ha => by rw [convex_measure_eq_lem_2754, hy.2.2 a ha, matrix_le_lem_152]⟩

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
  have hfin := d.convex_measure_ne_of_prime_lem hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P i
  simp only [ConvexMeasureNs1194.convex_measure_prop_lem_1492 hδ (abs_sum_integral_mem_lem_2 P hy) (abs_sum_integral_mem_lem_2 P hz) i, convex_measure_eq_lem_2754]
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [ConvexMeasureNs1194.convex_measure_prop_lem_1492 hδ hy hz i] at hfin ⊢; rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086]
  exact ENNReal.toReal_mono hfin (convex_measure_le_of_prime_lem_32 P _ _)

theorem abs_integral_le_of_prime_lem (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂FilteredRingGrading.complex_analytic_eq_lem_698 (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ≤ 2 * A.suppSumDef P y z := by
  have hX := abs_sum_integral_mem_lem_2 P (ConvexMeasureNs1194.box hδ (ConvexMeasureNs1194.abs_lt_lem_430 hδ hy) (ConvexMeasureNs1194.abs_lt_lem_430 hδ hz))
  have hY := ConvexMeasureNs1194.box hδ (abs_sum_integral_mem_lem_2 P (ConvexMeasureNs1194.abs_lt_lem_430 hδ hy)) (abs_sum_integral_mem_lem_2 P (ConvexMeasureNs1194.abs_lt_lem_430 hδ hz))
  have hI := sum_integral_mem_lem_2 (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => ConvexMeasureNs2062.rel ((A.primeDef_126 P (y ⊞₂ z)).step a) ((A.primeDef_126 P y ⊞₂ A.primeDef_126 P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (FilteredRingGrading.anti _ h)), top_unique (hY.2.1.symm.trans_le (FilteredRingGrading.anti _ h)),
        ConvexMeasureNs2062.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), ConvexMeasureNs2062.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [FilteredRingGrading.abs_integral_eq_lem_4 (by simp only [convex_measure_eq_lem_1674, FilteredRingGrading.convex_measure_eq_lem_1062]), hI, sum_mem_lem_1862 P hδ hy hz]
  gcongr with i; exact convex_measure_le_of_prime_lem_4 d hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P i

end ConvexMeasureNs62
end PlacedTensorLiouville
