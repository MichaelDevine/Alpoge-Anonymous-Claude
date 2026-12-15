import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs2960Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticOverNs

section Over
variable {A₀ : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] (B : CoreArithmeticNs2482 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem core_arithmetic_eq_of_matrix_lem_524 (π : Pair F) (t : Matrix κ ι ℤ) : (matrixMatrixDef_262 (𝓞 F) t).map π.tensor_liouville_le_lem_2 = matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) t := by
  ext i j
  simp [matrixMatrixDef_262]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem matrix_le_lem_258 (t : Matrix κ ι ℤ) : matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 F) t) = matrixMatrixDef_262 F t := by
  ext i j
  simp [matrixMatrixDef_262, matrixLinearDef_18]

theorem witt_subspace_le_of_matrix_lem_40 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (matrixMatrixDef_262 _ t) ≤ B.red π (S.map (matrixMatrixDef_262 F t)) := by
  simpa only [core_arithmetic_eq_of_matrix_lem_524, matrix_le_lem_258] using B.matrix_fld_2 π (matrixMatrixDef_262 (𝓞 F) t) S

theorem witt_subspace_eq_lem_2762 (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (by rw [B.convex_measure_eq_lem_6836, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem witt_subspace_eq_lem_3342 (R : Type) [CommRing R] (f : κ → ι) : matrixMatrixDef_262 R (matrixDef_76 ℤ f) = matrixDef_76 R f :=
  core_arithmetic_eq_lem_510 (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem witt_subspace_eq_lem_1232 (R : Type) [CommRing R] (f : κ → ι) :
    matrixMatrixDef_262 R (matrixDef_76 ℤ f).transpose = (matrixDef_76 R f).transpose := by
  rw [← witt_subspace_eq_lem_3342 R]
  rfl

private theorem matrix_linear_eq_lem_4232 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (U : ι → M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = Finset.univ.inf fun j => (U j).tensorLiouvilleDef_10 (matrixDef_76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open CoreArithmeticNs170.Sub in
theorem witt_subspace_eq_lem_1636 (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j => B.red π (U j) := by
  classical
  rw [matrix_linear_eq_lem_4232, matrix_linear_eq_lem_4232]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem _ ι) fun j => ?_)
  · rw [← witt_subspace_eq_lem_3342]
    exact submodule_matrix_iff_lem_4.1 ((witt_subspace_le_of_matrix_lem_40 B π (matrixDef_76 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (submodule_matrix_iff_lem_4.2 (witt_subspace_eq_lem_3342 F _ ▸ Finset.inf_le hj))))
  · rw [← witt_subspace_eq_lem_1232]
    exact (witt_subspace_le_of_matrix_lem_40 B π (matrixDef_76 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (witt_subspace_eq_lem_1232 F _ ▸ core_arithmetic_le_lem_416 U j))

theorem sum_mem_of_prime_lem_8 {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (CoreArithmeticFieldNs48.lam z R) = CoreArithmeticFieldNs48.lam (fun v => B.primeDef_126 π (z v)) R := by
  rw [CoreArithmeticFieldNs48.lam, CoreArithmeticFieldNs48.lam, witt_subspace_eq_lem_1636]
  rfl
end Over

variable (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem core_arithmetic_eq_lem_23040 (e : ℕ) : A.B.ConvexMeasureNs104 ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R)) :=
  CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top _) (by
    rw [CoreArithmeticFieldNs48.lam, matrix_linear_eq_lem_4232]
    exact CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem core_arithmetic_eq_lem_24502 (π : A.CoreArithmeticInjNs2) (E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k) (h : E.ArtinGaloisNs1788 π E') (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R)).map
          (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))).map
          (matrixMatrixDef_262 _ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))))).toReal := by
  have hΓ := CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one e
  have h_step_hyp_63162 : E'.polynomialRingsDef_1168 e = (A.B.red π (CoreArithmeticFieldNs48.lam E.z E.R)).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) := by
    rw [CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E' h.1 E.one, sum_mem_of_prime_lem_8, h.2.2, funext h.2.1]
  have g₁ := CoreArithmeticFieldNs48.core_arithmetic_eq_lem_23932 (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) (CoreArithmeticFieldNs48.lam E.z E.R)
  have g₂ := CoreArithmeticFieldNs48.core_arithmetic_eq_lem_23932 (matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))
    (A.B.red π (CoreArithmeticFieldNs48.lam E.z E.R))
  unfold CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 at g₁ g₂
  rw [← CoreArithmeticFieldNs48.matrix_abs_lt_lem_44] at g₁ g₂
  have below := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)))
    ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))
  have above := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 (PrimeZmodPrimeStruct π.1) (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).convex_measure_eq_lem_4092 (A.B.red π (CoreArithmeticFieldNs48.lam E.z E.R)) := by
    rw [A.B.matrix_linear_eq_of_finrank_lem_2, witt_subspace_eq_lem_2762]
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 (witt_subspace_le_of_matrix_lem_40 A.B π _ _), A.B.convex_measure_eq_lem_6836, hΓ, h_step_hyp_63162, ← g₁, ← g₂]
  rw [A.B.convex_measure_eq_lem_6836] at above
  rw [sum] at above
  rw [sum]
  linarith

end CoreArithmeticOverNs

open CoreArithmeticOverNs in
theorem core_arithmetic_eq_lem_6010 : CoreArithmeticOverNs := by
  intro A k E P s E' e h
  have artin_galois_eq_lem_548 := fun τ (hτ : τ ∈ s) => core_arithmetic_eq_lem_24502 A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((artin_galois_eq_lem_548 τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.convex_measure_le_of_matrix_lem_34 P s (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))
    ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))
  rw [← CoreArithmeticNs2482.matrixMatrixPrimeDef] at bound
  have fin : A.B.matrixMatrixPrimeDef P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))
      ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) _ (core_arithmetic_eq_lem_23040 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl artin_galois_eq_lem_548, ConvexMeasureReductionNs.dim]
  exact real

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
