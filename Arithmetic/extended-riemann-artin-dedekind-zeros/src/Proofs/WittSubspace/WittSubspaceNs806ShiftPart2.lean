module
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2 ConvexMeasureNs2026 MatrixLinearNs110

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := matrixDef_770 (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := matrixCoeffDef_6 X n n

theorem witt_subspace_eq_lem_2214 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [matrixDef_770]
theorem witt_subspace_eq_lem_1288 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    matrixCoeffDef_6 (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [matrixCoeffDef_6, ← pow_succ', coeff_X_pow]
theorem witt_subspace_eq_lem_1486 (u : ℤ) (e : ℕ) : matrixMatrixDef_262 ℚ (ev u e) = matrixDef_770 ((u : ℚ), 1) e := by
  ext k i
  simp [matrixMatrixDef_262, matrixDef_770]
theorem witt_subspace_eq_lem_1184 (n : ℕ) : matrixMatrixDef_262 ℚ (shift n) = matrixCoeffDef_6 X n n := by
  ext r i
  simp [matrixMatrixDef_262, witt_subspace_eq_lem_1288, apply_ite]
theorem padic_val_ne_zero_lem_8 (n e : ℕ) : matrixMatrixDef_262 ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [matrixMatrixDef_262, trunc, apply_ite]
private theorem witt_subspace_eq_of_sum_lem_28 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem sum_dvd_lem_24 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [matrixDef_770] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem witt_subspace_dvd_lem_26 (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert witt_subspace_eq_of_sum_lem_28 u n i using 2
  · simp [matrixDef_770]
  · simp [matrixDef_770, Matrix.mul_apply, trunc]
theorem matrix_dvd_lem_6 (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert witt_subspace_eq_of_sum_lem_28 u n (i + 1) using 1
  simp [matrixDef_770, Matrix.mul_apply, witt_subspace_eq_lem_1288, mul_sub, pow_succ, Matrix.intCast_apply]
theorem witt_subspace_le_of_matrix_lem_16 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).tensorLiouvilleDef_10 (matrixDef_76 R fun _ : Unit => j)).map c ≤ Z := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  have hsum : arithmeticAction M.W c x = ∑ j, arithmeticAction M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (h j) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2
    ⟨_, CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_32.1 (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem witt_subspace_eq_lem_62 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin n => U (j + (i + 1))).map (matrixCoeffDef_6 X n n) ≤
      sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580]
  rintro _ ⟨x, hx, rfl⟩
  refine (ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _).2 fun j => ?_
  simp only [matrix_sum_iff_lem_12, witt_subspace_eq_lem_1288, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ x).1 hx ⟨r, by omega⟩

variable {A : MatrixLinearNs110} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_eq_lem_28 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem padic_val_le_lem_10 (Γ : A.M.Sub (Fin e))
    (hlg : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev u e) Γ) = ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ)) ((A.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ))) ≤
      n * A.matrixMatrixPrimeDef ℓ (ev 0 e) Γ := by
  have hΓ := (A.prop_fld_224 ℓ Γ).1
  have hI := A.prop_fld_224 ℓ (IsAbsExistsPred156 (ev u e) Γ)
  have h0 := A.prop_fld_224 ℓ (IsAbsExistsPred156 (ev 0 e) Γ)
  refine (witt_subspace_le_lem_8 hI.1.1 ((A.pl ℓ).T.matrix_mem_fld_2 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [witt_subspace_eq_lem_3118 hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _) (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) hu (sum_dvd_lem_24 u) hΓ.2.1) le_sup_right)
      (sup_le (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) hu (fun k i => dvd_sub_comm.1 (sum_dvd_lem_24 u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ le_sup_left
theorem padic_val_le_lem_6 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (matrix_eq_zero_lem_168 : IsAbsExistsPred156 (trunc ℤ n e) Γ ≤ H) :
    (A.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ≤ (A.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) (pow_ne_zero n hu) (witt_subspace_dvd_lem_26 u n)
    (A.prop_fld_224 ℓ Γ).1.2.1
  rw [padic_val_eq_lem_28, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46] at h
  exact h.trans (sup_le_sup_right (CoreArithmeticNs170.Sub.matrix_le_lem_6 _
    ((A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone matrix_eq_zero_lem_168))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h_step_hyp_36930 : ∀ i : ℕ, (A.pl ℓ).T.tensorPower (i * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (U i)) ≤ 𝔫)
include mono top h_step_hyp_36930
theorem padic_val_prop_lem {H : A.M.Sub (Fin n)} (hN : IsAbsExistsPred156 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, ConvexMeasureNs2026.convex_measure_eq_lem_6178]
  have h₀ : A.IsPolynomialRingsExistsPred102 ℓ (F 0) ≤ 𝔫.tensorLiouvilleDef_10 (ev u n) := by
    rw [← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4]
    refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((A.IsPolynomialRingsExistsPred102 ℓ).monotone inf_le_right)).trans ?_
    rw [witt_subspace_eq_lem_3514]
    refine witt_subspace_le_of_matrix_lem_16 _ _ fun j => ?_
    rw [witt_subspace_eq_lem_2214, A.coeffAbsSumDef ℓ _ (A.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_eq_lem_28]
    exact h_step_hyp_36930 j
  have core_arithmetic_exists_lem_630 (i : ℕ) : (A.pl ℓ).T.tensorPower (padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (F (i + 1))) ≤
      A.IsPolynomialRingsExistsPred102 ℓ (F i) ⊔ 𝔫.tensorLiouvilleDef_10 (ev u n) := by
    rw [← A.coeffAbsSumDef ℓ _ (A.prop_fld_224 ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (matrix_sum_le_lem _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone ?_)
      rw [witt_subspace_eq_lem_1184]
      refine (CoreArithmeticNs170.Sub.matrix_le_lem _ _ _).trans (inf_le_inf ?_ (witt_subspace_eq_lem_62 U n i))
      simpa only [IsAbsExistsPred156, witt_subspace_eq_lem_1184] using hN
    ·
      rw [← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      refine (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) (pow_ne_zero n hu) (t' := 0)
        (matrix_dvd_lem_6 u) (A.prop_fld_224 ℓ _).1.2.1).trans ?_
      rw [CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54, bot_sup_eq, padic_val_eq_lem_28]
      simpa only [top, MatrixLinearNs110.core_arithmetic_eq_lem_14748] using h_step_hyp_36930 n
  have key := witt_subspace_le_lem_840 (H := fun i => A.IsPolynomialRingsExistsPred102 ℓ (F i)) (fun i => (A.prop_fld_224 ℓ _).1)
    (fun i => (A.IsPolynomialRingsExistsPred102 ℓ).monotone (inf_le_inf_left H (ConvexMeasureNs2026.convex_measure_le_lem_480 fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) core_arithmetic_exists_lem_630 n
  simp only [hFn, (A.prop_fld_224 ℓ _).2] at key
  rwa [CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10]
theorem padic_val_prop_lem_2 {Γ : A.M.Sub (Fin e)}
    (hlg : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev u e) Γ) = ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (matrix_eq_zero_lem_168 : IsAbsExistsPred156 (trunc ℤ n e) Γ ≤ H) (hN : IsAbsExistsPred156 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      n * A.matrixMatrixPrimeDef ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  have hI := A.prop_fld_224 ℓ (IsAbsExistsPred156 (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n)) 𝔫 := by
    refine (CoreArithmeticNs3730.convex_measure_le_lem_2076 _ (sup_le ((padic_val_le_lem_6 ℓ hu matrix_eq_zero_lem_168).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((Closed2.submodule_abs_le_lem_32 _ hI.1.1 Closed2.convex_measure_le_lem_3976).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, CoreArithmeticNs3730.core_arithmetic_le_lem_3660 _ (by simpa only [top, MatrixLinearNs110.core_arithmetic_eq_lem_14748] using h_step_hyp_36930 n)]
  refine le_trans ?_ (add_le_add (padic_val_le_lem_10 ℓ hu Γ hlg n) (padic_val_prop_lem ℓ hu mono top h_step_hyp_36930 hN))
  rw [← add_assoc]
  gcongr
  exact (CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _).trans (add_le_add le_rfl hrel)

end PlacedTensorLiouville.WittSubspaceNs806
