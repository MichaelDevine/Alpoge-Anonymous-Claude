import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville NumberField

variable {A : ConvexMeasureReductionNs} {ℓ : Nat.Primes}

private def IsMatrixPrimeLePred (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (i : ℕ) : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o

private theorem core_arithmetic_le_of_matrix_prime_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16) {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem matrix_le_lem_110 (S : A.M.Sub Unit) : A.B.IsPolynomialRingsExistsPred102 ℓ S ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  rw [A.B.prop_fld_2220, ← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748]
  exact (A.mvpoly_poly_coeff_ne_zero_lem ℓ).IsPolynomialRingsExistsPred102.mono le_top

private theorem witt_subspace_eq_of_matrix_lem_130 (b c : A.CoreArithmeticNs16) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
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

private theorem matrix_le_lem_190 (c : A.CoreArithmeticNs16) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  have h := matrix_le_lem_104 (ℓ := ℓ) c ⊤
  rwa [A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748] at h

private theorem witt_subspace_le_lem_566 (a : A.CoreArithmeticNs16) {i j : ℕ} (h : i ≤ j) : IsMatrixPrimeLePred A ℓ a j ≤ IsMatrixPrimeLePred A ℓ a i := by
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
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336)) (ConvexMeasureNs826.matrix_le_lem_220 S)
  have scalar : ∀ n : ℕ, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ S) (IsMatrixPrimeLePred A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [IsMatrixPrimeLePred, A.B.prime_ne_zero_fld ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_eq_lem_30 a n]
    simp only [c, ConvexMeasureReductionNs.dim]
    ring_nf
  have hle : IsMatrixPrimeLePred A ℓ a (i + 1) ≤ IsMatrixPrimeLePred A ℓ a i := witt_subspace_le_lem_566 a (Nat.le_succ i)
  have key := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (A := A.B.IsPolynomialRingsExistsPred102 ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ IsMatrixPrimeLePred A ℓ a i ⊓ IsMatrixPrimeLePred A ℓ a (i + 1) =
      A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ IsMatrixPrimeLePred A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, ← e, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_2318, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem padic_val_le_lem_32 (a : A.CoreArithmeticNs16) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (Z i)) 0) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ IsMatrixPrimeLePred A ℓ a i)
        (A.B.IsPolynomialRingsExistsPred102 ℓ (Z i) ⊔ IsMatrixPrimeLePred A ℓ a (i + 1)) := by
  set P := A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ IsMatrixPrimeLePred A ℓ a i
  set Y := A.B.IsPolynomialRingsExistsPred102 ℓ (Z i)
  set C := IsMatrixPrimeLePred A ℓ a (i + 1)
  have core_arithmetic_eq_lem_15176 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.finrank_le_lem_336)
  have hC : C ≤ IsMatrixPrimeLePred A ℓ a i := witt_subspace_le_lem_566 a (Nat.le_succ i)
  have det_eq_lem_342 := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_2974 P (Y ⊓ IsMatrixPrimeLePred A ℓ a i ⊔ C) C
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_linear_eq_lem_12718, padic_val_eq_lem_10 a ha U i, padic_val_eq_lem_10 a ha (Z i) i] at det_eq_lem_342
  have absDef_164 : Y ⊓ IsMatrixPrimeLePred A ℓ a i ⊔ C = (Y ⊔ C) ⊓ IsMatrixPrimeLePred A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel P (Y ⊓ IsMatrixPrimeLePred A ℓ a i ⊔ C) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel P (Y ⊔ C) := by
    refine (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.matrix_linear_le_lem_34 ?_
    rw [absDef_164, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ IsMatrixPrimeLePred A ℓ a i)]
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
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (witt_subspace_le_lem_566 a h) _)
  have chain : ∀ n, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (Z i)) 0) ≤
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
