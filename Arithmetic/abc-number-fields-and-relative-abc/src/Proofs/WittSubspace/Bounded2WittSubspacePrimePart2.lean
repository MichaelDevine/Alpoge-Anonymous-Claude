import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442Part2

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace WittSubspaceNs994

theorem witt_subspace_prop_of_prime_lem_78 {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : IsWittSubspaceExistsPred232 ℓ a b)
    (n : ℕ) :
    IsWittSubspaceExistsPred232 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem ideal_mem_of_coprime_lem {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem witt_subspace_exists_lem_6 {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem witt_subspace_ne_of_matrix_prime_lem {A : ConvexMeasureReductionNs} (h_step_hyp_54660 : MatrixLogPrimeStruct A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.CoreArithmeticNs16) (S : A.M.Sub ι) (hS : A.B.ConvexMeasureNs104 S) (ℓ : Nat.Primes) :
        A.B.primeMatrixPrimeDef ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := witt_subspace_exists_lem_6 fun p i => logHeightFinrankDef_2 (t p i)
  exact (h_step_hyp_54660 t S c ∅ hS hc hle).1 ℓ

theorem matrix_le_of_prime_lem_6 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ matrixPrimeDef_2 A ℓ a Z r :=
  le_sup_right

theorem padic_val_sum_mem_of_prime_lem (h_step_hyp_32852 : IsPadicValPrimeMonoNeZeroPred) (h_step_hyp_54516 : IsMatrixPrimeSumLePred) (InfPlacePrimeCardStruct : IsPrimeLePred6) {A : ConvexMeasureReductionNs}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (ℓ : Nat.Primes) (s : A.CoreArithmeticNs16) (Q e : ℕ)
    (a : Fin k → A.CoreArithmeticNs16) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ IsWittSubspaceExistsPred234 ℓ (a v) (s - N v * Q))
    (matrix_linear_eq_lem_10524 : Pairwise fun v w => IsWittSubspaceExistsPred232 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (A.B.op ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e)
          (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e))) := by
  refine (Finset.sum_le_sum fun v _ => h_step_hyp_32852 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_step_hyp_54516 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => matrixPrimeDef_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => witt_subspace_prop_of_prime_lem_78 ℓ.2 (matrix_linear_eq_lem_10524 hvw) (2 * R))
    fun v => ⟨matrix_le_of_prime_lem_6 _ _ _ _ _, InfPlacePrimeCardStruct A C ℓ s (a v) Q e v (ha v).2⟩

end WittSubspaceNs994

open WittSubspaceNs994 in
theorem witt_subspace_eq_lem_178 : WittSubspaceNs994 := by
  intro h_step_hyp_32852 h_step_hyp_54516 InfPlacePrimeCardStruct h_step_hyp_3644 h_step_hyp_50730 core_arithmetic_le_lem_4802 A k R H N z C s Q h_step_hyp_36746 coeff_ne_zero_of_val_lem hQ h_le_hyp_532
  obtain ⟨-, h_step_hyp_54660⟩ := h_step_hyp_36746
  set u : Fin k → A.CoreArithmeticNs16 := fun v => s - (N v : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (coeff_ne_zero_of_val_lem v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.CoreArithmeticNs16) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, ideal_mem_of_coprime_lem h_le_hyp_532 _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, log_height_le_lem_26, ha, matrix_linear_eq_lem_10524, hx⟩ := h_step_hyp_3644 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    log_height_le_lem_26, hx, ?_⟩
  obtain ⟨-, hint, -, h_eq_hyp_126, -⟩ := core_arithmetic_le_lem_4802 A C s Q coeff_ne_zero_of_val_lem hQ
  set y := coreArithmeticDef_210 C s Q with hy
  have hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.convexMeasureDef_462 v, C.range v] at this
  have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, h_eq_hyp_126, -⟩ := core_arithmetic_le_lem_4802 A C s Q coeff_ne_zero_of_val_lem hQ
  have hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.convexMeasureDef_462 v, C.range v] at this
  have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) - ConvexMeasureNs826.matrixLinearDef_900
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.primeMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := witt_subspace_ne_of_matrix_prime_lem h_step_hyp_54660 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))
      (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := padic_val_sum_mem_of_prime_lem h_step_hyp_32852 h_step_hyp_54516 InfPlacePrimeCardStruct C ℓ s Q (j + 1) (a ℓ)
        ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (matrix_linear_eq_lem_10524 ℓ)
    rw [← (h_eq_hyp_126 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_eq_hyp_126 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (coreArithmeticDef_210 C s Q).integrable_integral_eq_of_tendsto_lem) * (R - (z v).integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem
      (coreArithmeticDef_210 C s Q).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) - ConvexMeasureNs826.matrixLinearDef_900
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_step_hyp_50730 A (coreArithmeticDef_210 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (diff_on_diff_exists_lem_8 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) - ConvexMeasureNs826.matrixLinearDef_900
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.primeMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (diff_on_diff_exists_lem_8 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [ConvexMeasureReductionNs.dim]
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville NumberField

variable {A : ConvexMeasureReductionNs} {ℓ : Nat.Primes}

private def IsMatrixPrimeLePred (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (i : ℕ) : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o

private theorem core_arithmetic_le_of_matrix_prime_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16)
    {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem matrix_le_lem_110 (S : A.M.Sub Unit) : A.B.IsPolynomialRingsExistsPred102 ℓ S ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [A.B.prop_fld_2220, ← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).IsPolynomialRingsExistsPred102.mono le_top

private theorem witt_subspace_eq_of_matrix_lem_130 (b c : A.CoreArithmeticNs16) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem matrix_eq_lem_82 (c : A.CoreArithmeticNs16) :
    matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [matrixLinearDef_18]

private theorem matrix_le_lem_104 (c : A.CoreArithmeticNs16) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ S) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ S := by
  refine (A.B.matrix_fld_12 ℓ _ S).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ?_)
  rw [matrix_eq_lem_82]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ S).trans_eq (CoreArithmeticNs170.Sub.matrix_eq_lem S)

private theorem matrix_le_lem_190 (c : A.CoreArithmeticNs16) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  have h := matrix_le_lem_104 (ℓ := ℓ) c ⊤
  rwa [A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748] at h

private theorem witt_subspace_le_lem_566 (a : A.CoreArithmeticNs16) {i j : ℕ} (h : i ≤ j) : IsMatrixPrimeLePred A ℓ a j ≤
    IsMatrixPrimeLePred A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [IsMatrixPrimeLePred, IsMatrixPrimeLePred, pow_add, ← witt_subspace_eq_of_matrix_lem_130, A.B.op_mul]
  exact core_arithmetic_le_of_matrix_prime_lem_2 _ (matrix_le_lem_190 _)

private theorem witt_subspace_le_of_mono_lem (a : A.CoreArithmeticNs16) {Z : ℕ → A.M.Sub Unit} (IsConvexMeasureExistsPred82 : Monotone Z) {i r : ℕ} (hi : i < r) :
    matrixPrimeDef_2 A ℓ a Z r ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (Z i) ⊔ IsMatrixPrimeLePred A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (witt_subspace_le_lem_566 a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((matrix_le_lem_104 _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono (IsConvexMeasureExistsPred82 hj)))
  · exact le_sup_of_le_right ((core_arithmetic_le_of_matrix_prime_lem_2 _ (matrix_le_lem_110 _)).trans (witt_subspace_le_lem_566 a hj))

private theorem padic_val_eq_lem_30 (a : A.CoreArithmeticNs16) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem padic_val_eq_lem_10 (a : A.CoreArithmeticNs16) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ IsMatrixPrimeLePred A ℓ a i) (IsMatrixPrimeLePred A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * ConvexMeasureNs826.matrixLinearDef_900 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336))
      (ConvexMeasureNs826.matrix_le_lem_220 S)
  have scalar : ∀ n : ℕ, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ S) (IsMatrixPrimeLePred A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [IsMatrixPrimeLePred, A.B.prime_ne_zero_fld ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_eq_lem_30 a n]
    simp only [c, ConvexMeasureReductionNs.dim]
    ring_nf
  have hle : IsMatrixPrimeLePred A ℓ a (i + 1) ≤ IsMatrixPrimeLePred A ℓ a i :=
      witt_subspace_le_lem_566 a (Nat.le_succ i)
  have key := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (A := A.B.IsPolynomialRingsExistsPred102 ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ IsMatrixPrimeLePred A ℓ a i ⊓ IsMatrixPrimeLePred A ℓ a (i + 1) =
      A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ IsMatrixPrimeLePred A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, ← e, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem padic_val_le_lem_32 (a : A.CoreArithmeticNs16) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (Z i)) 0) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ IsMatrixPrimeLePred A ℓ a i)
        (A.B.IsPolynomialRingsExistsPred102 ℓ (Z i) ⊔ IsMatrixPrimeLePred A ℓ a (i + 1)) := by
  set P := A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ IsMatrixPrimeLePred A ℓ a i
  set Y := A.B.IsPolynomialRingsExistsPred102 ℓ (Z i)
  set C := IsMatrixPrimeLePred A ℓ a (i + 1)
  have core_arithmetic_eq_lem_15176 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336)
  have hC : C ≤ IsMatrixPrimeLePred A ℓ a i := witt_subspace_le_lem_566 a (Nat.le_succ i)
  have det_eq_lem_342 := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_2974 P (Y ⊓ IsMatrixPrimeLePred A ℓ a i ⊔ C) C
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_linear_eq_lem_12718, padic_val_eq_lem_10 a ha U i, padic_val_eq_lem_10 a ha (Z i) i] at det_eq_lem_342
  have absDef_164 : Y ⊓ IsMatrixPrimeLePred A ℓ a i ⊔ C = (Y ⊔ C) ⊓ IsMatrixPrimeLePred A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel P (Y ⊓ IsMatrixPrimeLePred A ℓ a i ⊔ C) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel P (Y ⊔ C) := by
    refine (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_linear_le_lem_34 ?_
    rw [absDef_164, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ IsMatrixPrimeLePred A ℓ a i)]
  rw [hP] at det_eq_lem_342
  refine le_trans ?_ (tsub_le_iff_right.2 det_eq_lem_342)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg core_arithmetic_eq_lem_15176 (ConvexMeasureNs826.matrix_le_lem_220 _))]
  rcases le_total (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem witt_subspace_eq_lem_2076 : IsPadicValPrimeMonoNeZeroPred := by
  intro A ℓ a Z r U ha IsConvexMeasureExistsPred82
  set X := matrixPrimeDef_2 A ℓ a Z r
  set V := A.B.IsPolynomialRingsExistsPred102 ℓ U
  set W : ℕ → (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit := fun i => V ⊓ (X ⊔ IsMatrixPrimeLePred A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (witt_subspace_le_lem_566 a h) _)
  have chain : ∀ n, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (Z i)) 0) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ IsMatrixPrimeLePred A ℓ a (i + 1) ≤ X ⊔ IsMatrixPrimeLePred A ℓ a i :=
      sup_le_sup_left (witt_subspace_le_lem_566 a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ IsMatrixPrimeLePred A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318]
    refine (padic_val_le_lem_32 a ha Z i U).trans ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.core_arithmetic_le_lem_42 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (witt_subspace_le_of_mono_lem a IsConvexMeasureExistsPred82 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : IsMatrixPrimeLePred A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W 0) (W r) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W 0) X := by
    refine (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_linear_le_lem_34 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have core_arithmetic_eq_lem_15176 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg core_arithmetic_eq_lem_15176 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_2076 inf_le_left X

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3246
variable {A : ConvexMeasureReductionNs}

theorem log_le_lem_1074 {s : A.CoreArithmeticNs16} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    logHeightFinrankDef_2 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have discrLogAbsDef_8 : house ((Q : A.CoreArithmeticNs16) : A.F) = Q := by
    rw [show ((Q : A.CoreArithmeticNs16) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1) () i : A.CoreArithmeticNs16) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [ConvexMeasureNs2026.matrixDef_770, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.CoreArithmeticNs16) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.CoreArithmeticNs16) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [discrLogAbsDef_8, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [logHeightFinrankDef_2, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_step_hyp_9322) key)

theorem matrix_eq_lem_1256 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.CoreArithmeticNs16) (b : Matrix κ ι A.CoreArithmeticNs16) :
    matrixLinearDef_18 (a * b) = matrixLinearDef_18 a * matrixLinearDef_18 b :=
  Matrix.map_mul

theorem matrix_le_lem_258 {ι κ : Type} (t : Matrix κ ι ℤ) : matrixLinearDef_18 (matrixMatrixDef_262 A.CoreArithmeticNs16 t) = matrixMatrixDef_262 A.F t := by
  ext k i
  simp [matrixMatrixDef_262, matrixLinearDef_18]

theorem prime_coprime_ne_lem (e : ℕ) : ConvexMeasureNs2026.matrixDef_770 ((0 : A.CoreArithmeticNs16), (1 : A.CoreArithmeticNs16)) e =
    matrixMatrixDef_262 A.CoreArithmeticNs16 (ConvexMeasureNs2026.matrixDef_770 ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [ConvexMeasureNs2026.matrixDef_770, matrixMatrixDef_262]

theorem core_arithmetic_le_of_prime_coprime_lem (matrix_linear_mem_of_ideal_lem_42 : MatrixCoprimeStruct) (h_step_hyp_49114 : ConvexMeasureNs1442 A) {q : Nat.Primes} {n : A.X q}
    (h_step_hyp_23066 : A.B.IsStable q n) {s : A.CoreArithmeticNs16} {Q j : ℕ} (hc : IsCoprime s (Q : A.CoreArithmeticNs16))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.primeMatrixPrimeDef q (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) S ≠ ∞) :
    A.B.primePrimeDef_26 q S n ≤ A.B.primePrimeDef_26 q (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.primePrimeDef_26 q (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.primeMatrixPrimeDef q (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := matrix_linear_mem_of_ideal_lem_42 A.CoreArithmeticNs16 s Q hc
  obtain ⟨hinv, matrix_linear_eq_of_mvpoly_poly_lem_12, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := ConvexMeasureNs2026.matrixDef_770 ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (matrixLinearDef_18 (m (j + 1)))
  have ht' : t = matrixMatrixDef_262 A.CoreArithmeticNs16 e₀ * m (j + 1) := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, prime_coprime_ne_lem]
  have h_step_hyp_18522 : matrixLinearDef_18 t = matrixMatrixDef_262 A.F e₀ * matrixLinearDef_18 (m (j + 1)) := by
    rw [ht', matrix_eq_lem_1256, matrix_le_lem_258]
  have himage : (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) = S₁.map (matrixMatrixDef_262 A.F e₀) := by
    rw [h_step_hyp_18522, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  have h_step_hyp_56312 : (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : A.M.Sub Unit)).map (matrixLinearDef_18 (m (j + 1))) =
      S₁ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [h_step_hyp_18522, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
  have hS := h_step_hyp_49114.1.matrix_eq_fld q (m (j + 1)) (m' (j + 1)) S n hinv h_step_hyp_23066
  have hK := h_step_hyp_49114.1.matrix_eq_fld q (m (j + 1)) (m' (j + 1))
      (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : A.M.Sub Unit)) n
    hinv h_step_hyp_23066
  rw [h_step_hyp_56312] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.IsPolynomialRingsExistsPred102 q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).matrix_eq_lem_1346]
  have h_step_hyp_34472 : A.B.IsPolynomialRingsExistsPred102 q (S₁ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.IsPolynomialRingsExistsPred102 q S₁ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 e₀ ⊥ := by
    rw [A.B.core_arithmetic_eq_of_matrix_prime_lem_12, hbot]
  have hle : (A.B.IsPolynomialRingsExistsPred102 q S₁).map e₀ ≤ A.B.IsPolynomialRingsExistsPred102 q (S₁.map (matrixMatrixDef_262 A.F e₀)) := by
    have h := A.B.matrix_fld_12 q (matrixMatrixDef_262 A.CoreArithmeticNs16 e₀) S₁
    rwa [A.B.matrix_eq_fld_2, matrix_le_lem_258] at h
  have complex_analytic_eq_lem_858 : A.B.op q t (A.B.IsPolynomialRingsExistsPred102 q S) ≤ (A.B.IsPolynomialRingsExistsPred102 q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrix_eq_fld_2]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (A.B.matrix_fld_12 q _ S)
  have hrel : (A.mvpoly_poly_coeff_ne_zero_lem q).T.rel (A.B.IsPolynomialRingsExistsPred102 q (S₁.map (matrixMatrixDef_262 A.F e₀))) ((A.B.IsPolynomialRingsExistsPred102 q S₁).map e₀) ≤
      A.B.primeMatrixPrimeDef q t S := by
    rw [CoreArithmeticNs2482.primeMatrixPrimeDef, himage]
    exact MatrixLinearNs938.convex_measure_le_lem_3936 _ _ complex_analytic_eq_lem_858
  have h_eq_hyp_1326 := Closed2.convex_measure_le_of_matrix_lem_28 e₀ (A.B.prop_fld_224 q S₁).1 (h_step_hyp_34472 ▸ (A.B.prop_fld_224 q _).1)
    (A.B.prop_fld_224 q (S₁.map (matrixMatrixDef_262 A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [CoreArithmeticNs2482.primePrimeDef_26]
  rw [h_step_hyp_34472]
  linarith [ENNReal.toReal_mono hfin hrel]

end CoreArithmeticNs3246

open CoreArithmeticNs3246 in
theorem core_arithmetic_eq_lem_17332 : CoreArithmeticNs3246 := by
  intro matrix_linear_mem_of_ideal_lem_42 A q n s Q j S 𝔓 h_step_hyp_49114 h_step_hyp_23066 hQ hc hs h_step_hyp_38392 hq t
  obtain ⟨coeff_ne_zero_of_val_lem, hvol⟩ := h_step_hyp_49114.2 t S (j * Real.log Q) (insert q 𝔓) h_step_hyp_38392
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => log_le_lem_1074 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := core_arithmetic_le_of_prime_coprime_lem matrix_linear_mem_of_ideal_lem_42 h_step_hyp_49114 h_step_hyp_23066 hc S (coeff_ne_zero_of_val_lem q)
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) ≤ 1 := by
    have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_top : (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [ConvexMeasureNs826.card_eq_lem_38, Fintype.card_unit, Nat.cast_one, one_mul, A.mass_2] at h
  have h_step_hyp_22378 : 0 ≤ idealFinrankLogDef A.F := by unfold idealFinrankLogDef; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_step_hyp_22378 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [logPrimeDef_4, finrankLogDef_12]
  push_cast at hvol ⊢
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
