import Proofs.CoreArithmetic.AllDegreesFormMatrixMatrix52

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace WittSubspaceNs622
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : WittSubspaceNs156 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrix_eq_lem_94 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [matrixLinearDef_18]
  rw [← core_arithmetic_eq_of_finrank_matrix_lem E.b_eq, ← E.st.map, ht, matrix_eq_lem_1802 hc']

private theorem matrix_le_lem_172 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S)).map (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => c)) ≤ A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S) := by
  have key := A.convex_measure_eq_of_matrix_lem_88 ℓ (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrix_eq_lem_94 E c hc S] at key

private theorem finrank_matrix_eq_lem_2 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)) =
      (A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S)).map (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set MatrixLinearNs1520 := A.IsPolynomialRingsExistsPred102 ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.prop_fld_224 ℓ (E.st.e Unit S)).1
  have hC : MatrixLinearNs1520 ∈ T.C _ := hpure.1
  have h_mem_hyp_3060 : O ∈ T.C _ := Closed2.convex_measure_le_lem_3976
  refine le_antisymm ?_ (le_inf (matrix_le_lem_172 E ℓ a ha S) (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hpure.2.1))
  set Y := MatrixLinearNs1520 ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.matrix_mem_fld_2 R O h_mem_hyp_3060)
  set Z := O ⊓ Y.tensorLiouvilleDef_10 R
  have IsConvexMeasureExistsPred82 : Z ∈ T.C _ := T.convex_measure_prop_of_matrix_lem_4 R O h_mem_hyp_3060 Y hY
  have h_step_hyp_5020 : Z.map R = Y := by
    rw [CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_lt_hyp_2124 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a')
  have h_eq_hyp_1778 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matrixMatrixDef_262 (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matrixMatrixDef_262,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show lin_indep_eq_lem ω _ * lin_indep_eq_lem ω _ = _
    rw [← core_arithmetic_eq_of_matrix_lem_768, e1, core_arithmetic_eq_of_matrix_lem_664, finrank_matrix_lt_lem_4]
    exact Matrix.ext fun i j => by simp only [matrixMatrixDef_262, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.tensorPower (padicValInt ℓ q) Z := A.witt_subspace_eq_zero_of_prime_lem_2 ℓ Z IsConvexMeasureExistsPred82 q hq
  have h2 : MatrixLinearNs1520 ⊓ O.map (q • 1) = T.tensorPower (padicValInt ℓ q) MatrixLinearNs1520 := by
    rw [A.witt_subspace_eq_zero_of_prime_lem_2 ℓ O h_mem_hyp_3060 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ MatrixLinearNs1520 ⊓ O.map (q • 1) := by
    rw [← h_eq_hyp_1778, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, h_step_hyp_5020]
    exact le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans (matrix_le_lem_172 E ℓ a' h_lt_hyp_2124 S))
      (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← h_step_hyp_5020]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((Closed2.submodule_abs_le_lem_32 _ IsConvexMeasureExistsPred82 hC).1 h3)

theorem padic_val_finrank_matrix_eq_lem (hs : E.IsPadicValFinrankMatrixNeZeroPred fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.coreArithmeticDef_1062 ℓ h Unit S) (h.matrixMatrixDef_52 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [MatrixLinearNs110.matrixMatrixPrimeDef] at hidx
  rw [matrix_eq_lem_94 E a ha S] at hidx
  have hrel := h.rel (E.coreArithmeticDef_1062 ℓ h Unit S) (h.matrixMatrixDef_52 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have complex_analytic_eq_lem_858 : h.e Unit (h.matrixMatrixDef_52 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (lin_indep_eq_lem ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [WittSubspaceNs156.matrixMatrixDef_52, OrderIso.apply_symm_apply, h.matrix_linear_eq_lem_10182]
  rw [E.core_arithmetic_eq_lem_11672, complex_analytic_eq_lem_858, ← (A.pl ℓ).T.prop_fld_2318,
    finrank_matrix_eq_lem_2 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S =
      padicValInt ℓ (Algebra.norm ℤ a) * ConvexMeasureNs826.matrixLinearDef_900 S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end WittSubspaceNs622
end Arithmetic2.AllDegreesForm
