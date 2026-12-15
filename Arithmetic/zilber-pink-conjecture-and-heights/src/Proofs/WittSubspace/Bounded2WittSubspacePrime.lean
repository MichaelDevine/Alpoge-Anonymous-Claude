import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace WittSubspaceNs994

theorem witt_subspace_prop_of_prime_lem_78 {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : IsWittSubspaceExistsPred232 ℓ a b) (n : ℕ) :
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

theorem witt_subspace_exists_lem_6 {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem witt_subspace_ne_of_matrix_prime_lem {A : ConvexMeasureReductionNs} (h_step_hyp_54660 : MatrixLogPrimeStruct A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.CoreArithmeticNs16) (S : A.M.Sub ι) (hS : A.B.ConvexMeasureNs104 S) (ℓ : Nat.Primes) : A.B.primeMatrixPrimeDef ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := witt_subspace_exists_lem_6 fun p i => logHeightFinrankDef_2 (t p i)
  exact (h_step_hyp_54660 t S c ∅ hS hc hle).1 ℓ

theorem matrix_le_of_prime_lem_6 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ matrixPrimeDef_2 A ℓ a Z r :=
  le_sup_right

theorem padic_val_sum_mem_of_prime_lem (h_step_hyp_32852 : IsPadicValPrimeMonoNeZeroPred) (h_step_hyp_54516 : IsMatrixPrimeSumLePred) (InfPlacePrimeCardStruct : IsPrimeLePred6) {A : ConvexMeasureReductionNs} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (ℓ : Nat.Primes) (s : A.CoreArithmeticNs16) (Q e : ℕ)
    (a : Fin k → A.CoreArithmeticNs16) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ IsWittSubspaceExistsPred234 ℓ (a v) (s - N v * Q))
    (matrix_linear_eq_lem_10524 : Pairwise fun v w => IsWittSubspaceExistsPred232 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (A.B.op ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e) (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e))) := by
  refine (Finset.sum_le_sum fun v _ => h_step_hyp_32852 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_step_hyp_54516 A ℓ k (fun v => a v ^ (2 * R)) (fun v => matrixPrimeDef_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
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
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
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
        max (ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.primeMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := witt_subspace_ne_of_matrix_prime_lem h_step_hyp_54660 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))
      (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := padic_val_sum_mem_of_prime_lem h_step_hyp_32852 h_step_hyp_54516 InfPlacePrimeCardStruct C ℓ s Q (j + 1) (a ℓ) ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (matrix_linear_eq_lem_10524 ℓ)
    rw [← (h_eq_hyp_126 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_eq_hyp_126 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (coreArithmeticDef_210 C s Q).integrable_integral_eq_of_tendsto_lem) * (R - (z v).integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 C s Q).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_step_hyp_50730 A (coreArithmeticDef_210 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (diff_on_diff_exists_lem_8 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.primeMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (diff_on_diff_exists_lem_8 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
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
