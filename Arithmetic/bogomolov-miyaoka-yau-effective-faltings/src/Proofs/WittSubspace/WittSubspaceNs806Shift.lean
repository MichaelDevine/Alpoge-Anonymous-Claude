module

public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLe

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2 ConvexMeasureNs2026 MatrixLinearNs110

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := matrixDef_770 (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := matrixCoeffDef_6 X n n

theorem witt_subspace_eq_lem_2214 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [matrixDef_770]
theorem witt_subspace_eq_lem_1288 {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    matrixCoeffDef_6 (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [matrixCoeffDef_6, ← pow_succ', coeff_X_pow]
theorem witt_subspace_eq_lem_1486 (u : ℤ) (e : ℕ) : matrixMatrixDef_262 ℚ (ev u e) = matrixDef_770 ((u : ℚ), 1) e := by
  ext k i
  simp [matrixDef_770]
theorem witt_subspace_eq_lem_1184 (n : ℕ) : matrixMatrixDef_262 ℚ (shift n) = matrixCoeffDef_6 X n n := by
  ext r i
  simp [witt_subspace_eq_lem_1288]
theorem padic_val_ne_zero_lem_8 (n e : ℕ) : matrixMatrixDef_262 ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem sum_dvd_lem_24 (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [witt_subspace_eq_lem_2214, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem witt_subspace_eq_of_sum_lem_20 (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem witt_subspace_dvd_lem_26 (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, witt_subspace_eq_lem_2214, trunc] using witt_subspace_eq_of_sum_lem_20 u n i
theorem matrix_dvd_lem_6 (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := witt_subspace_eq_of_sum_lem_20 u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, witt_subspace_eq_lem_2214, witt_subspace_eq_lem_1288, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem witt_subspace_le_of_matrix_lem_16 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).tensorLiouvilleDef_10 (matrixDef_76 R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction M.W c x = ∑ j, arithmeticAction M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [matrix_sum_iff_lem_12]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, core_arithmetic_iff_lem_32.1 (core_arithmetic_iff_lem_1006.1 hx j hj), rfl⟩

theorem witt_subspace_eq_lem_62 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin n => U (j + (i + 1))).map (matrixCoeffDef_6 X n n) ≤ sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun r => ?_
  have e : (fun _ : Unit => arithmeticAction M.W (matrixCoeffDef_6 (X : K[X]) n n) x r) =
      ∑ j, matrixCoeffDef_6 (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [matrix_sum_iff_lem_12]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [witt_subspace_eq_lem_1288]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (matrix_linear_iff_lem_502 _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : MatrixLinearNs110} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_eq_lem_28 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem padic_val_le_lem_10 (Γ : A.M.Sub (Fin e)) (hlg : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev u e) Γ) = ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ)) ((A.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ))) ≤ n * A.matrixMatrixPrimeDef ℓ (ev 0 e) Γ := by
  have hΓ := (A.prop_fld_224 ℓ Γ).1
  refine (witt_subspace_le_lem_8 (A.prop_fld_224 ℓ _).1.1 ((A.pl ℓ).T.matrix_mem_fld_2 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [witt_subspace_eq_lem_3118 (A.prop_fld_224 ℓ _).1 (A.prop_fld_224 ℓ (IsAbsExistsPred156 (ev 0 e) Γ)).1
    (by rw [(A.prop_fld_224 ℓ _).2, (A.prop_fld_224 ℓ _).2, hlg]) (A.convex_measure_eq_of_matrix_lem_88 ℓ _ Γ) (A.convex_measure_eq_of_matrix_lem_88 ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) hu (sum_dvd_lem_24 u) hΓ.2.1) le_sup_right)
      (sup_le (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) hu (fun k i => dvd_sub_comm.1 (sum_dvd_lem_24 u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.convex_measure_le_lem_3936 _ le_sup_left

theorem padic_val_le_lem_6 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (matrix_eq_zero_lem_168 : IsAbsExistsPred156 (trunc ℤ n e) Γ ≤ H) :
    (A.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ≤ (A.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padic_val_eq_lem_28]
  refine (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) (pow_ne_zero n hu) (witt_subspace_dvd_lem_26 u n) (A.prop_fld_224 ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.matrix_eq_lem_46]
  exact matrix_le_lem_6 _ ((A.convex_measure_eq_of_matrix_lem_88 ℓ _ Γ).trans ((A.IsPolynomialRingsExistsPred102 ℓ).mono matrix_eq_zero_lem_168))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h_step_hyp_36930 : ∀ i : ℕ, (A.pl ℓ).T.tensorPower (i * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (U i)) ≤ 𝔫)
include mono top h_step_hyp_36930

theorem padic_val_prop_lem {H : A.M.Sub (Fin n)} (hN : IsAbsExistsPred156 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, convex_measure_eq_lem_6178, inf_top_eq]
  have low : (A.pl ℓ).T.tensorPower (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_eq_lem_28, ← core_arithmetic_eq_lem_14748, ← top]
    exact h_step_hyp_36930 n
  have h := witt_subspace_le_lem_840 (H := fun i => A.IsPolynomialRingsExistsPred102 ℓ (F i)) (Z := 𝔫.tensorLiouvilleDef_10 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.prop_fld_224 ℓ _).1)
    (fun i => (A.IsPolynomialRingsExistsPred102 ℓ).mono (inf_le_inf_left H (convex_measure_le_lem_480 fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.prop_fld_224 ℓ _).2, (A.prop_fld_224 ℓ _).2, last, ← CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10] at h
  ·
    refine ((A.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_right).trans (matrix_iff_lem_18.1 ?_)
    rw [witt_subspace_eq_lem_3514]
    refine witt_subspace_le_of_matrix_lem_16 _ _ fun j => ?_
    rw [witt_subspace_eq_lem_2214, A.coeffAbsSumDef ℓ _ (A.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_eq_lem_28]
    exact h_step_hyp_36930 j
  ·
    have pure := (A.prop_fld_224 ℓ (F (i + 1))).1
    rw [← A.coeffAbsSumDef ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (matrix_sum_le_lem _ _ _).trans (sup_le_sup ((A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).mono ?_)) (matrix_iff_lem_18.1 ?_))
    · refine (matrix_le_lem _ _ _).trans (inf_le_inf hN ?_)
      rw [witt_subspace_eq_lem_1184]
      exact witt_subspace_eq_lem_62 U n i
    · rw [Sub.matrix_eq_lem_46]
      refine (padic_val_le_of_matrix_lem (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ) (pow_ne_zero n hu) (matrix_dvd_lem_6 u) pure.2.1).trans ?_
      rwa [matrix_abs_lt_lem_54, bot_sup_eq]

theorem padic_val_prop_lem_2 {Γ : A.M.Sub (Fin e)} (hlg : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev u e) Γ) = ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (matrix_eq_zero_lem_168 : IsAbsExistsPred156 (trunc ℤ n e) Γ ≤ H) (hN : IsAbsExistsPred156 (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (H ⊓ sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      n * A.matrixMatrixPrimeDef ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  have low : (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← core_arithmetic_eq_lem_14748, ← top]
    exact h_step_hyp_36930 n
  have pure := (A.prop_fld_224 ℓ (IsAbsExistsPred156 (ev u e) Γ)).1
  have mid : (A.IsPolynomialRingsExistsPred102 ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) Γ)) ≤
      (A.pl ℓ).T.tensorPower (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.IsPolynomialRingsExistsPred102 ℓ H).map (ev u n) :=
    sup_le ((padic_val_le_lem_6 ℓ hu matrix_eq_zero_lem_168).trans_eq (sup_comm _ _))
      (((submodule_abs_le_lem_32 _ pure.1 convex_measure_le_lem_3976).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.convex_measure_le_lem_2076 mid 𝔫
  rw [CoreArithmeticNs3730.core_arithmetic_le_lem_3660 _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.convex_measure_le_lem_2974 _ _ 𝔫).trans (add_le_add (padic_val_le_lem_10 ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (padic_val_prop_lem ℓ hu mono top h_step_hyp_36930 hN)

end PlacedTensorLiouville.WittSubspaceNs806
