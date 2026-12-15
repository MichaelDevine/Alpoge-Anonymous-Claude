import Proofs.CombinatoricsGraph.AllDegreesFormMatrix444Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart29

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem witt_subspace_ne_zero_lem_282 {a : 𝓞 𝔽} (ha : a ≠ 0) : MatrixLinearNs110.IsAbsExistsPred156 (matrixDef_444 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [MatrixLinearNs110.IsAbsExistsPred156, matrix_eq_lem_1008 ω E.b E.b_eq (ι := ι), ← E.st.map, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (IsUnit.mk0 _ ha'),
    CoreArithmeticNs170.Sub.matrix_eq_lem]

private theorem finrank_eq_lem_122 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_444 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : matrixMatrixDef_262 ℚ (matrixDef_444 ω ι b) * matrixMatrixDef_262 ℚ (matrixDef_444 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : matrixMatrixDef_262 ℚ (matrixDef_444 ω ι b * matrixDef_444 ω ι a) =
        matrixMatrixDef_262 ℚ (matrixDef_444 ω ι b) * matrixMatrixDef_262 ℚ (matrixDef_444 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← matrix_eq_lem_1818, mul_comm, ← hb, matrix_eq_lem_704]
    ext i j
    simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_444 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_444 ω ι a)) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_444 ω ι b)) ⊥) :=
        CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le
    _ = ⊥ := by
        rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, hinv, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (IsUnit.mk0 _ hN), CoreArithmeticNs170.Sub.matrix_eq_lem_2506]

theorem witt_subspace_eq_of_prime_lem_10 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι (a * b)) (E.st.e ι S) =
      A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S) + A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι b) (E.st.e ι S) := by
  have h := MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_18 ℓ (matrixDef_444 ω ι a) (matrixDef_444 ω ι b) (E.st.e ι S)
  rw [witt_subspace_ne_zero_lem_282 E S hb, MatrixLinearNs110.card_eq_lem_12, finrank_eq_lem_122 ha, inf_bot_eq, MatrixLinearNs110.matrix_eq_lem_1346,
    (A.pl ℓ).T.convex_measure_eq_zero_lem_766 bot_le, add_zero, ← matrix_eq_lem_1818] at h
  exact h

theorem padic_val_finrank_eq_of_prime_lem (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S)) := by
  have h1 : matrixMatrixDef_262 ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [matrixMatrixDef_262, Matrix.one_apply]
  rw [matrix_eq_lem_704, MatrixLinearNs110.padic_val_eq_of_matrix_lem ℓ hq, MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ (Matrix.one_mul 1), zero_add, MatrixLinearNs110.IsAbsExistsPred156, h1,
    CoreArithmeticNs170.Sub.matrix_eq_lem, E.st.matrixLinearDef_900, Fintype.card_fin]

theorem witt_subspace_ne_of_prime_lem_4 (hS : A.ConvexMeasureNs104 (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.matrixMatrixPrimeDef ℓ (matrixDef_444 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  exact MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ hS)

theorem finrank_eq_lem_166 (char : WittSubspaceStruct324) (hS : A.ConvexMeasureNs104 (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.tau_2 (matrixDef_444 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S * logNorm a := by
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (E.st.e ι S) = finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S := by rw [E.st.matrixLinearDef_900, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := log_ne_zero_lem_10 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.tau_2 (matrixDef_444 ω ι x) (E.st.e ι S)) (ConvexMeasureNs826.matrixLinearDef_900 (E.st.e ι S)) C (ConvexMeasureNs826.matrix_le_lem_220 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [MatrixLinearNs110.tau_2]
    rw [← (MatrixLinearNs110.log_prime_eq_of_matrix_lem (d.summable _ _ hS)).tsum_add (MatrixLinearNs110.log_prime_eq_of_matrix_lem (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.matrix_ne_lem_22, witt_subspace_eq_of_prime_lem_10 E S p hx hy,
      ENNReal.toReal_add (witt_subspace_ne_of_prime_lem_4 E S hS p x) (witt_subspace_ne_of_prime_lem_4 E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have h_step_hyp_6472 := d.IsAbsExistsPred156 (matrixDef_444 ω ι x) (E.st.e ι S) hS (inj_eq_lem_282 ω hx)
    rw [witt_subspace_ne_zero_lem_282 E S hx] at h_step_hyp_6472
    have h1 := hC₁ x hx
    have h2 := log_card_le_of_matrix_lem_4 (matrixDef_444 ω ι x)
    have h3 : ConvexMeasureNs826.matrixLinearDef_900 (E.st.e ι S) * Real.log (matrixMatrixDef_2 (matrixDef_444 ω ι x)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (E.st.e ι S) * (logHeightFinrankDef_2 x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (ConvexMeasureNs826.matrix_le_lem_220 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : matrixMatrixDef_262 ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [matrixMatrixDef_262, Matrix.one_apply]
    have h0 : A.logPrimeSumDef_10 (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.tau_2 (matrixDef_444 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [MatrixLinearNs110.matrix_log_prime_ne_lem (d.summable _ _ hS), matrix_eq_lem_704, MatrixLinearNs110.log_abs_eq_of_matrix_lem_2 hq, h0, zero_add, MatrixLinearNs110.IsAbsExistsPred156, h1,
      CoreArithmeticNs170.Sub.matrix_eq_lem, ENNReal.toReal_ofReal (mul_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _) (Real.log_nonneg polynomial_rings_eq_lem_774)), artinGaloisDef,
      max_eq_right polynomial_rings_eq_lem_774]

end Arithmetic2.AllDegreesForm
