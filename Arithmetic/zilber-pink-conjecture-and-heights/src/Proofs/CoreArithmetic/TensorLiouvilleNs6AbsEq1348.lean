module

public import Proofs.CoreArithmetic.FieldToF
public import Proofs.WittSubspace.WittSubspaceNs806ShiftPart2
public import Proofs.MatrixLinear.TensorLiouvilleNs6CoreArithmeticEq
public import Proofs.CoreArithmetic.TensorLiouvilleNs6MatrixEq1188
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticLePart2
public import Proofs.WittSubspace.TensorLiouvilleNs6WittSubspaceEq
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticEqPart2

@[expose] public section

noncomputable section
open Polynomial
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem abs_eq_lem_1348 {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.artin_galois_mem_lem_24 (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.artin_galois_mem_lem_24 (pow_ne_zero k ha) ha, abs_eq_lem_1348 ha k]
    ring

theorem matrix_eq_lem_1886 (S : B.T.Sub ι) : B.polynomial_rings_le_of_nat_deg_lem (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54, map_bot]

open Classical in
def matrixDef_756 {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem matrix_lt_lem_36 {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (matrixDef_756 (R := O) j) = matrixDef_756 j := by
  ext k i
  simp only [toF, Matrix.map_apply, matrixDef_756]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem poly_matrix_coeff_lt_lem (n : ℕ) : toF (𝔽 := 𝔽) (ConvexMeasureNs2026.matrixCoeffDef_6 (X : O[X]) n n) = ConvexMeasureNs2026.matrixCoeffDef_6 (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, ConvexMeasureNs2026.matrixCoeffDef_6, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem core_arithmetic_prop_of_sum_lem_88 (a : O) (n : ℕ) : ConvexMeasureNs2026.matrixDef_770 (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (matrixDef_756 j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [matrixDef_756, ConvexMeasureNs2026.matrixDef_770]
  · intro b _ hb
    simp [matrixDef_756, Ne.symm hb]
  · simp

theorem core_arithmetic_le_lem_2448 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.tensorPower ((i * B.val a : ℕ) : ℝ) (B.IsPolynomialRingsExistsPred102 (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.polynomial_rings_le_of_nat_deg_lem (matrixDef_756 j) Y ≤ B.IsPolynomialRingsExistsPred102 (U j)) : B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) Y ≤ N := by
  classical
  rw [core_arithmetic_prop_of_sum_lem_88]
  refine Finset.sum_induction _ (fun t => B.polynomial_rings_le_of_nat_deg_lem t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.submodule_le_of_matrix_lem t t' Y).trans (sup_le h h')
  · rw [matrix_eq_lem_1886]
    exact bot_le
  · intro j _
    have hmul : B.polynomial_rings_le_of_nat_deg_lem (a ^ (j : ℕ) • (matrixDef_756 j : Matrix Unit (Fin n) O)) Y =
        B.polynomial_rings_le_of_nat_deg_lem (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_756 j) Y) := by
      rw [B.core_arithmetic_eq_of_matrix_prime_lem_16, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.polynomial_rings_le_of_nat_deg_lem (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.IsPolynomialRingsExistsPred102 (U j)) :=
          (B.matrix_le_lem_250 _).monotone_l (hY j)
      _ = B.T.tensorPower (B.val (a ^ (j : ℕ)) : ℝ) (B.IsPolynomialRingsExistsPred102 (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.prop_fld_224 _).1.1
      _ ≤ N := by
          rw [B.abs_eq_lem_1348 ha]
          exact hN j

omit [IsDomain O] in
theorem matrix_dvd_lem_10 (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (ConvexMeasureNs2026.matrixDef_770 (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - ConvexMeasureNs2026.matrixCoeffDef_6 (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (ConvexMeasureNs2026.matrixDef_770 (a, 1) n * ConvexMeasureNs2026.matrixCoeffDef_6 (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, ConvexMeasureNs2026.matrixDef_770, ConvexMeasureNs2026.matrixCoeffDef_6, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [ConvexMeasureNs2026.matrixDef_770, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem core_arithmetic_le_lem_3100 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.tensorPower ((i * B.val a : ℕ) : ℝ) (B.IsPolynomialRingsExistsPred102 (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_coeff_eq_hyp_48 : H.map (ConvexMeasureNs2026.matrixCoeffDef_6 (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.tensorPower (B.val a : ℝ) (B.IsPolynomialRingsExistsPred102 (H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U (j + (i + 1)))) ≤
      B.IsPolynomialRingsExistsPred102 (H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i)) ⊔ B.core_arithmetic_eq_of_prime_lem_4 (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) N := by
  classical
  have hS := (B.prop_fld_224 (H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U (j + (i + 1)))).1
  have mvpoly_poly_supp_mem_lem_114 : B.polynomial_rings_le_of_nat_deg_lem (a • (1 : Matrix (Fin n) (Fin n) O)) (B.IsPolynomialRingsExistsPred102 (H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U (j + (i + 1))))
      = B.T.tensorPower (B.val a : ℝ) (B.IsPolynomialRingsExistsPred102 (H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← mvpoly_poly_supp_mem_lem_114]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = ConvexMeasureNs2026.matrixCoeffDef_6 (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - ConvexMeasureNs2026.matrixCoeffDef_6 (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.submodule_le_of_matrix_lem _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.convex_measure_eq_of_matrix_lem_88 _ _) (B.IsPolynomialRingsExistsPred102.monotone ?_)
    rw [poly_matrix_coeff_lt_lem]
    refine le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans h_coeff_eq_hyp_48) ?_
    exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (WittSubspaceNs806.witt_subspace_eq_lem_62 U n i)
  · refine (B.matrix_le_lem_250 (ConvexMeasureNs2026.matrixDef_770 (a, 1) n)).le_u ?_
    rw [B.core_arithmetic_eq_of_matrix_prime_lem_16]
    refine (B.core_arithmetic_le_of_matrix_lem_68 (pow_ne_zero n ha) (matrix_dvd_lem_10 a n) hS.1 hS.2.1).trans ?_
    rw [matrix_eq_lem_1886, bot_sup_eq, B.abs_eq_lem_1348 ha, ← B.core_arithmetic_eq_lem_14748, ← top]
    exact hN n

theorem padic_val_prop_lem {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.tensorPower ((i * B.val a : ℕ) : ℝ) (B.IsPolynomialRingsExistsPred102 (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_coeff_eq_hyp_48 : H.map (ConvexMeasureNs2026.matrixCoeffDef_6 (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) (B.IsPolynomialRingsExistsPred102 H)) N +
      ENNReal.ofReal (B.val a * ConvexMeasureNs826.matrixLinearDef_900 (H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * ConvexMeasureNs826.matrixLinearDef_900 H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.ConvexMeasureNs26 (B.IsPolynomialRingsExistsPred102 (F i)) := fun i => (B.prop_fld_224 _).1
  have mono' : ∀ i, B.IsPolynomialRingsExistsPred102 (F i) ≤ B.IsPolynomialRingsExistsPred102 (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.IsPolynomialRingsExistsPred102.monotone (inf_le_inf_left _ (ConvexMeasureNs2026.convex_measure_le_lem_480 fun j => mono (by omega)))
  have h₀ : B.IsPolynomialRingsExistsPred102 (F 0) ≤ B.core_arithmetic_eq_of_prime_lem_4 (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) N := by
    refine (B.matrix_le_lem_250 _).le_u (B.core_arithmetic_le_lem_2448 ha hN fun j => (B.matrix_le_lem_250 _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).tensorLiouvilleDef_10 (toF (matrixDef_756 (R := O) j)) := by
      rw [matrix_lt_lem_36, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').tensorLiouvilleDef_10 (matrixDef_756 (R := 𝔽) j')) j
    exact (B.IsPolynomialRingsExistsPred102.monotone hle).trans ((B.core_arithmetic_eq_of_matrix_prime_lem_12 _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.tensorPower (B.val a : ℝ) (B.IsPolynomialRingsExistsPred102 (F (i + 1))) ≤ B.IsPolynomialRingsExistsPred102 (F i) ⊔ B.core_arithmetic_eq_of_prime_lem_4 (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.core_arithmetic_le_lem_3100 ha top hN h_coeff_eq_hyp_48 i
  have hc := WittSubspaceNs806.witt_subspace_le_lem_840 pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, ConvexMeasureNs2026.convex_measure_eq_lem_6178, inf_top_eq]
  have hF0 : F 0 = H ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.prop_fld_224 _).2, (B.prop_fld_224 _).2] at hc
  have e : B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) (B.IsPolynomialRingsExistsPred102 H)) N =
      B.T.rel (B.IsPolynomialRingsExistsPred102 H) (B.core_arithmetic_eq_of_prime_lem_4 (ConvexMeasureNs2026.matrixDef_770 (a, 1) n) N) := by
    rw [← B.core_arithmetic_eq_of_matrix_lem_672]
    exact (CoreArithmeticNs3730.matrix_linear_eq_lem_12718 _ _ _).symm
  rw [e]
  exact hc

end AnalyticZeroFree.Field.TensorLiouvilleNs6
