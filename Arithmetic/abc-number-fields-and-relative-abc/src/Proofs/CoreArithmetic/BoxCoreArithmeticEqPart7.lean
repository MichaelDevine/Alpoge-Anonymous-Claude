import Proofs.ConvexMeasure.BoxPrime280Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3782

theorem core_arithmetic_eq_of_matrix_lem_524 (A : ConvexMeasureReductionNs) (π : A.CoreArithmeticInjNs2) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (matrixMatrixDef_262 (𝓞 A.F) t).map π.tensor_liouville_le_lem_2 = matrixMatrixDef_262 _ t := by
  ext k i
  simp

theorem matrix_le_lem_258 (A : ConvexMeasureReductionNs) {ι κ : Type} (t : Matrix κ ι ℤ) : matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 A.F) t) = matrixMatrixDef_262 A.F t := by
  ext k i
  simp

theorem witt_subspace_le_of_matrix_lem_40 (A : ConvexMeasureReductionNs) (π : A.CoreArithmeticInjNs2) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (matrixMatrixDef_262 _ t) ≤ A.B.red π (S.map (matrixMatrixDef_262 A.F t)) := by
  simpa only [core_arithmetic_eq_of_matrix_lem_524, matrix_le_lem_258] using A.B.matrix_fld_2 π (matrixMatrixDef_262 (𝓞 A.F) t) S

theorem core_arithmetic_le_of_matrix_prime_lem_10 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) := by
  simpa only [A.B.matrix_eq_fld_2, matrix_le_lem_258] using A.B.matrix_fld_12 ℓ (matrixMatrixDef_262 (𝓞 A.F) t) S

theorem core_arithmetic_eq_lem_17206 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matrixMatrixDef_262 R (matrixDef_76 ℤ f) = matrixDef_76 R f :=
  core_arithmetic_eq_lem_510 (Int.castRingHom R) f

theorem core_arithmetic_eq_lem_17992 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matrixMatrixDef_262 R (matrixDef_76 ℤ f).transpose = (matrixDef_76 R f).transpose := by
  rw [← core_arithmetic_eq_lem_17206 R]
  rfl

theorem core_arithmetic_eq_lem_14370 (R : Type) [CommRing R] (J : Type) :
    matrixMatrixDef_262 R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem core_arithmetic_le_lem_4676 (A : ConvexMeasureReductionNs) (π : A.CoreArithmeticInjNs2) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => A.B.red π (S j) := by
  rw [CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_5466 fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 ?_
  have h := witt_subspace_le_of_matrix_lem_40 A π (matrixDef_76 ℤ fun i : Unit => (i, j)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S)
  rw [core_arithmetic_eq_lem_17206, core_arithmetic_eq_lem_17206] at h
  refine h.trans ((A.B.red π).mono (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.2 ?_))
  rw [CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_5466 S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem matrix_le_of_prime_lem_2 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S j) ≤ (A.B.IsPolynomialRingsExistsPred102 ℓ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (matrixDef_76 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, matrixDef_76]
  have inc : (S j).map (matrixMatrixDef_262 A.F (matrixDef_76 ℤ fun i : Unit => (i, j)).transpose) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 S := by
    rw [core_arithmetic_eq_lem_17992]
    exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_6246 S j
  have key := CoreArithmeticNs170.Sub.matrix_le_lem_6 (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((core_arithmetic_le_of_matrix_prime_lem_10 A ℓ _ (S j)).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono inc))
  rwa [CoreArithmeticNs170.Sub.matrix_eq_lem_46, one, CoreArithmeticNs170.Sub.matrix_eq_lem] at key

theorem finrank_sum_le_of_prime_lem (A : ConvexMeasureReductionNs) (P : Nat.Primes) (s' : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.IsPolynomialRingsExistsPred102 P (s.sup S)) (s.sup fun j => A.B.IsPolynomialRingsExistsPred102 P (S j)) := by
  have h := A.B.convex_measure_le_of_matrix_lem_34 P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : s => S j)
  rw [core_arithmetic_eq_lem_14370, CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, Finset.univ_eq_attach, Finset.sup_attach s S, core_arithmetic_eq_lem_14370] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.convex_measure_le_lem_3936 _ ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_4676 A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [CoreArithmeticNs170.Sub.convex_measure_eq_lem_6930, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.convex_measure_le_lem_3936 _ (Finset.sup_le fun j hj => matrix_le_of_prime_lem_2 A P (fun j : s => S j) (⟨j, hj⟩ : s))

end CoreArithmeticNs3782

open CoreArithmeticNs3782 in
theorem core_arithmetic_eq_lem_2688 (fin : CoreArithmeticNs528) : CoreArithmeticNs3782 := by
  intro A y z R P s' i polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have step : ∀ {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y z : M.F}, ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (convex_measure_iff_lem_166.2 hy).convex_measure_prop_lem_1492 one_pos (convex_measure_iff_lem_166.2 hz) i
  have hfin := (fin A y z R i polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz).1 P
  rw [primeDef_280, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (finrank_sum_le_of_prime_lem A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.zmodZmodDef ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.zmodZmodDef ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.zmodZmodDef ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, step hy hz, step (ConvexMeasureReductionNs.convex_measure_eq_lem_2164 _ hy) (ConvexMeasureReductionNs.convex_measure_eq_lem_2164 _ hz)]
  simp only [ConvexMeasureReductionNs.convex_measure_eq_lem_2754]
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (Finset.sup_mono_fun fun j _ => (A.zmodZmodDef ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [ConvexMeasureNs2062.rel, inf_eq_right.2 low, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 low]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
