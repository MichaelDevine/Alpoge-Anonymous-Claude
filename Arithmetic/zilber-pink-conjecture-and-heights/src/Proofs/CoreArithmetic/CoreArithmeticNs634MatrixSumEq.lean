import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.CoreArithmetic.CoreArithmeticNs634NormSumLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs634
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : PolynomialRingsNs280} {N : Fin a → IsPolynomialRingsEqPred490 D.n ℚ} {R : ℕ} {x y y' w : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_sum_eq_zero_lem_8 (z : V a) : ad D.L ℂ (sumDef_266 N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [sumDef_266, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
theorem matrix_linear_le_lem_2088 (h : IsInjEqZeroPred R N) (z z' h_step_hyp_54474 : V a) : ad D.L ℂ (sumDef_266 N z) * ad D.L ℂ (sumDef_266 N z') * ad D.L ℂ (sumDef_266 N h_step_hyp_54474) = 0 := by
  simp only [matrix_sum_eq_zero_lem_8, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : IsInjEqZeroPred R N) (z z' : V a) : D.e2 (sumDef_266 N (z + z')) = D.e2 (sumDef_266 N z) * D.e2 (sumDef_266 N z') := by
  have k : Commute (ad D.L ℂ (sumDef_266 N z)) (ad D.L ℂ (sumDef_266 N z')) := by
    rw [matrix_sum_eq_zero_lem_8, matrix_sum_eq_zero_lem_8]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, (h.2.2 i j i).1, sum_eq_zero_lem_176])
  show matrixLinearDef_1088 _ = matrixLinearDef_1088 _ * matrixLinearDef_1088 _
  rw [← core_arithmetic_eq_lem_11994 k (matrix_linear_le_lem_2088 h _ _ _) (matrix_linear_le_lem_2088 h _ _ _)]
  simp only [matrix_sum_eq_zero_lem_8, Pi.add_apply, add_smul, sum_add_distrib]
theorem val_mem_lem (h : IsInjEqZeroPred R N) (hx : x ∈ D.X) {z z' : V a} (t : D.SchemesCurvesNs116 (sumDef_266 N z) x y) : D.SchemesCurvesNs116 (sumDef_266 N z') y y' ↔ D.SchemesCurvesNs116 (sumDef_266 N (z' + z)) x y' := by
  have artinGaloisDef_260 := fun z => (core_arithmetic_mem_lem_478 D).1 (sumDef_266 N z) ((pow_three' _).trans (matrix_linear_le_lem_2088 h z z z))
  have := (((core_arithmetic_mem_lem_478 D).2.2 x hx).2.2.2 _ y (artinGaloisDef_260 z) t).2.1 _ y' (artinGaloisDef_260 z')
  rwa [← add h] at this
theorem polynomial_rings_mem_of_separable_val_lem (hx : x ∈ D.X) : D.SchemesCurvesNs116 (sumDef_266 N 0) x x := ⟨hx, by simp [sumDef_266, e2, sum_eq_zero_lem_176]⟩
theorem ex (h : IsInjEqZeroPred R N) (mvpolyPolyIdealDef_138 : ∀ j, MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.SchemesCurvesNs116 (sumDef_266 N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, polynomial_rings_mem_of_separable_val_lem hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := mvpolyPolyIdealDef_138 j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (val_mem_lem h hx t).1 (by simpa [sumDef_266, Pi.single_apply] using t')⟩
theorem core_arithmetic_eq_of_matrix_lem_184 (c : ℂ) (r : Fin a → ℝ) : (sumDef_266 N fun j => c * r j) = c • mvpoly_poly_eq_lem_10 (U (matrix_linear_prop_of_prime_lem_26 ∘ N) r) := funext fun i => by
  simp [sumDef_266, U, mvpoly_poly_eq_lem_10, mul_sum, mul_assoc]
theorem core_arithmetic_eq_lem_19620 {r : Fin a → ℝ} : IsCoreArithmeticEqPred1610 (matrix_linear_prop_of_prime_lem_26 ∘ N) r x y ↔ D.SchemesCurvesNs116 (sumDef_266 N fun j => I * r j) x y := by rw [core_arithmetic_eq_of_matrix_lem_184, IsCoreArithmeticEqPred1610]
theorem tensor_liouville_le_lem_258 (l : D.n ≤ X) (h : AbelianHeightsNs314 X k (D.exp_norm_exists_lem_6 y)) (v : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_38 D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem norm_le_lem_148 : matrixLinearDef_38 D y (mvpoly_poly_eq_lem_10 w) = w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ w := by rw [matrixLinearDef_38, ← matrix_linear_eq_of_matrix_lem_1158]; simp [dotProduct, mvpoly_poly_eq_lem_10]
theorem sumDef_80 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (s1 : ArtinGaloisNs46) (g : CoreArithmeticNs1034 D R) (r : R ≤ X) {e h f : IsPolynomialRingsEqPred490 D.n ℝ} (idealDef_134 : CoreArithmeticNs1322 e h f) (core_arithmetic_eq_lem_16174 : MatrixLinearProductsNs e) (n1 : ‖e‖ ≤ X) (polynomial_rings_not_lem_24 : ‖h‖ ≤ X)
    (convexMeasureDef_106 : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : AbelianHeightsNs314 X 5 (D.exp_norm_exists_lem_6 x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (t • e)) x y) {c : ℤ} (matrixDef_798 : IsComplexAnalyticEqPred180 h c w)
    (polynomial_rings_le_lem_1608 : IsPolynomialRingsNeZeroPred10 X 1 w) : (w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ w) * (1 + t) ^ c ≤ absDef_436 6 X := by
  rw [show I • mvpoly_poly_eq_lem_10 (t • e) = (I * t) • mvpoly_poly_eq_lem_10 e from funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_assoc]] at tr
  have b : ContainsSpecialLinear X := le_trans g.matrix_linear_le_lem_2338.1 r
  have core_arithmetic_le_lem_5120 : X ≤ X ^ 8 := (pow_one X).symm.trans_le (core_arithmetic_ne_zero_lem_632 b (by decide))
  have core_arithmetic_le_lem_310 : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 core_arithmetic_le_lem_5120
  have core_arithmetic_le_lem_4402 := core_arithmetic_le_lem_5336 5 X
  have nb : absDef_436 4 (X ^ 8) * X ^ 2 ≤ absDef_436 6 X := ((Nat.mul_le_mul ((core_arithmetic_le_lem_4264 4 (core_arithmetic_le_lem_5828 b)).trans_eq (witt_subspace_eq_lem_1726 4 1 X).symm)
    (Nat.pow_le_pow_left core_arithmetic_le_lem_4402 2)).trans_eq (pow_succ' ..).symm).trans ((core_arithmetic_ne_zero_lem_632 (le_trans b core_arithmetic_le_lem_4402) (by decide)).trans (core_arithmetic_le_lem_5828 (le_trans b core_arithmetic_le_lem_4402)))
  rw [← norm_le_lem_148]
  refine (s1 D _ _ _ _ _ t (le_trans b core_arithmetic_le_lem_5120) (submodule_le_lem_136 g.matrix_linear_le_lem_2338.2 (r.trans core_arithmetic_le_lem_5120)) (matrix_linear_mem_lem_2604 tr.1) idealDef_134 (n1.trans core_arithmetic_le_lem_310) (polynomial_rings_not_lem_24.trans core_arithmetic_le_lem_310) (convexMeasureDef_106.trans core_arithmetic_le_lem_310) t0
    (fun v => ((linear_recurrence_eq_lem_486 D R _ g idealDef_134.1 core_arithmetic_eq_lem_16174 t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (tensor_liouville_le_lem_258 (g.matrix_linear_le_lem_2338.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ matrixDef_798).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (polynomial_rings_le_lem_1608 r).trans_eq (pow_one _)
theorem det_eq_lem_342 {e h f : IsPolynomialRingsEqPred490 D.n ℚ} (t : CoreArithmeticNs1322 e h f) : CoreArithmeticNs1322 (matrix_linear_prop_of_prime_lem_26 e) (matrix_linear_prop_of_prime_lem_26 h) (matrix_linear_prop_of_prime_lem_26 f) :=
  ⟨polyDef_8 t.1, by rw [matrix_linear_eq_lem_6016, t.2.1], by rw [matrix_linear_eq_lem_6016, t.2.2.1]; ext; simp [matrix_linear_prop_of_prime_lem_26], by rw [matrix_linear_eq_lem_6016, t.2.2.2]; ext; simp [matrix_linear_prop_of_prime_lem_26]⟩
theorem polynomial_rings_exists_lem_350 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (s1 : ArtinGaloisNs46) (hg : MatrixLinearNs1216) (sl : IsAbsSumExistsPred12) (g : CoreArithmeticNs1034 D R) (matrixLinearDef_216 : IsInjEqZeroPred R N) (mvpolyPolyIdealDef_138 : ∀ j, MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (N j)))
    {t : Fin a → ℝ} (matrix_linear_eq_lem_6810 : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (matrixLinearDef_1328 : ‖x‖ ≤ R) (tr : D.SchemesCurvesNs116 (sumDef_266 N fun j => I * t j) x y) :
    ArtinGaloisNs3170 (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.matrix_linear_le_lem_2338.1 g.matrix_linear_le_lem_2338.2 matrixLinearDef_216 mvpolyPolyIdealDef_138
  have r : R < A 1 R := lt_ack_right 6 R
  have matrix_linear_le_lem_238 : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : ContainsSpecialLinear X := le_trans g.matrix_linear_le_lem_2338.1 r.le
  have b' : 65536 ≤ X := b
  have matrix_linear_le_lem_2338 : ConvexMeasurePermNs D.L X := submodule_le_lem_136 g.matrix_linear_le_lem_2338.2 r.le
  have n := matrix_linear_le_lem_2338.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have core_arithmetic_le_lem_5742 : (X : ℝ) ^ 2 ≤ absDef_436 2 X := core_arithmetic_eq_lem_192 b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ absDef_436 2 X := by nlinarith [IsCoreArithmeticEqPred2 b]
  have bp : AbelianHeightsNs314 X 1 (MatrixLinearNs2372.matrixMatrixDef_80 P) := fun i j => IsAbsPropPred2 (sp i j)
  have core_arithmetic_eq_lem_16174 : ∀ k, MatrixLinearProductsNs (U (matrix_linear_prop_of_prime_lem_26 ∘ N) (complex_analytic_eq_lem_4 k)) := fun k w i x hx => core_arithmetic_eq_of_matrix_lem_184 w (complex_analytic_eq_lem_4 k) ▸ ex matrixLinearDef_216 mvpolyPolyIdealDef_138 hx _ fun j => by
    rw [complex_analytic_eq_lem_4]; split_ifs <;> simpa using i
  have idealDef_134 : ∀ k, CoreArithmeticNs1322 (U (matrix_linear_prop_of_prime_lem_26 ∘ N) (complex_analytic_eq_lem_4 k)) (matrix_linear_prop_of_prime_lem_26 (h k)) (matrix_linear_prop_of_prime_lem_26 (f k)) := fun k => norm_sum_le_lem_4 N k ▸ det_eq_lem_342 (H k).1
  have matrixDef_798 : ∀ m i, IsComplexAnalyticEqPred180 (matrix_linear_prop_of_prime_lem_26 (h m)) (l m i) ((MatrixLinearNs2372.matrixMatrixDef_80 P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, MatrixLinearNs2372.matrixMatrixDef_80]
  have x0 := core_arithmetic_le_lem_5336 2 X
  have s : ComplexAnalyticNs18 (absDef_436 2 X) (matrix_linear_prop_of_prime_lem_26 ∘ N) (fun k => matrix_linear_prop_of_prime_lem_26 (h k)) (MatrixLinearNs2372.matrixMatrixDef_80 P) (MatrixLinearNs2372.matrixMatrixDef_80 P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, submodule_le_lem_136 matrix_linear_le_lem_2338 x0, mul_nonsing_inv _ (by rw [matrix_det_sum_eq_lem]; exact (Int.cast_ne_zero.2 d).isUnit), matrixDef_798, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (core_arithmetic_eq_lem_192 b (by nlinarith)), (bp.core_arithmetic_eq_lem_90 b n d).up (core_arithmetic_eq_lem_192 b (by nlinarith)),
      (core_arithmetic_eq_lem_9792 b matrix_linear_le_lem_2338).up (core_arithmetic_eq_lem_192 b (by nlinarith)),
      fun k => (euclid_norm_eq_lem_8 (sh k)).trans x1⟩, fun x hx r => ⟨fun abelianHeightsDef_526 => (ex matrixLinearDef_216 mvpolyPolyIdealDef_138 hx (fun j => I * r j) fun j => by simpa using abelianHeightsDef_526 j).imp
        fun _ t => core_arithmetic_eq_lem_19620.2 t, fun y t r' y' => by simpa only [core_arithmetic_eq_lem_19620, Pi.add_def, Complex.ofReal_add, mul_add] using val_mem_lem matrixLinearDef_216 hx (core_arithmetic_eq_lem_19620.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (absDef_436 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (sumDef_80 linear_recurrence_eq_lem_486 s1 g (r.le.trans (x0.trans c)) (idealDef_134 k) (core_arithmetic_eq_lem_16174 k) ((nu_2 (matrixLinearDef_216.1.trans r.le) (fun j => (euclid_norm_eq_lem_8 (matrixLinearDef_216.2.1 j)).trans r') k).trans (core_arithmetic_le_lem_5742.trans c'))
         
          (((euclid_norm_eq_lem_8 (sh k)).trans x1).trans c') (((euclid_norm_eq_lem_8 (sf k)).trans x1).trans c') hx m t0 (by rwa [IsCoreArithmeticEqPred1610, core_arithmetic_le_lem_22] at tr) (matrixDef_798 k i)
            fun r => bp.up ((core_arithmetic_eq_lem_192 b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (idealDef_134 k) (core_arithmetic_eq_lem_16174 k)⟩
  have v := s.all hx ((sumProdDef_16 b matrix_linear_le_lem_2338 bp (matrixLinearDef_1328.trans (by linarith))).up (core_arithmetic_eq_lem_192 b (by nlinarith))) (norm_sum_le_lem matrix_linear_eq_lem_6810 t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (core_arithmetic_eq_lem_19620.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans matrix_linear_le_lem_238)), (s.up (core_arithmetic_le_lem_5336 _ _)).fin v ?_⟩
  rw [← witt_subspace_eq_lem_1726, ← witt_subspace_eq_lem_1726]
  exact (core_arithmetic_le_lem_4780 (by have := matrixLinearDef_216.1; omega)).trans matrix_linear_le_lem_238
theorem abelian_heights_le_lem_94 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (s1 : ArtinGaloisNs46) (hg : MatrixLinearNs1216) (sl : IsAbsSumExistsPred12) : IsAbsExistsPred366 := fun D R a N g matrixLinearDef_216 mvpolyPolyIdealDef_138 t t0 x hx matrixLinearDef_1328 y tr =>
  polynomial_rings_exists_lem_350 (N := N ∘ Tuple.sort (-t)) linear_recurrence_eq_lem_486 s1 hg sl g ⟨matrixLinearDef_216.1, fun _ => matrixLinearDef_216.2.1 _, fun _ _ _ => matrixLinearDef_216.2.2 _ _ _⟩ (fun _ => mvpolyPolyIdealDef_138 _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx matrixLinearDef_1328
    (by rw [sumDef_266] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs634
