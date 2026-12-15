module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleWittSubspace454
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart8

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs2276
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem core_arithmetic_eq_lem_12726 (h₀ : A.ConvexMeasureNs104 S₀) (hU : A.ConvexMeasureNs104 U) : A.ConvexMeasureNs104 (S₀ ⊓ U.tensorLiouvilleDef_10 t) := convex_measure_eq_lem_690 h₀ (matrix_eq_lem_860 t hU)

theorem log_card_abs_le_lem_10 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.tensorLiouvilleDef_10 t).map t = U := by
  rw [submodule_matrix_eq_lem_14, ht, top_inf_eq]

theorem log_card_abs_le_lem_12 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.ConvexMeasureNs104 U) {q : ℚ} (hq : 0 < q)
    (hn : IsAbsMatrixLePred t q) : |d.matrixDef_590 S₀ t U - (d.matrixDef_868 S₀ t - d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ U) (fromCols t (q • 1)) +
      ConvexMeasureNs826.matrixLinearDef_900 U * Real.log q)| ≤ 3 * coreArithmeticDef_2634 (2 * Fintype.card ι + 1) := by
  classical
  set K := matrix_linear_prop_lem_1388 S₀ U ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with h_step_hyp_26958
  have hK : A.ConvexMeasureNs104 K := matrix_eq_lem_688 (convex_measure_eq_lem_7706 h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have prop_fld_846 : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      arithmeticAction A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [h_step_hyp_26958, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_122, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.tensorLiouvilleDef_10 t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := prop_fld_846.1 hx
    rw [matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero]
    exact ⟨ha, matrix_linear_iff_of_matrix_lem.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.tensorLiouvilleDef_10 t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [matrix_eq_lem_2080, core_arithmetic_eq_lem_248, convex_measure_eq_lem_5700]
    refine prop_fld_846.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (arithmeticAction A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.tensorLiouvilleDef_10 t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]; exact matrix_le_lem_6 t fst
    · exact (congrArg (CoreArithmeticNs170.Sub.map · _) e₂).trans_le ((CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _).symm.trans_le (matrix_le_lem_6 _ graph))
  have up := prod_eq_lem_2 d (core_arithmetic_eq_lem_12726 h₀ hU) hK one_pos
    (show IsAbsMatrixLePred (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [matrix_abs_lt_lem_80 k i, matrix_eq_lem_1934 k i])
    fst (by rw [← e₁, sub_self, matrix_abs_lt_lem]; exact le_top) image
  have down := prod_eq_lem_2 d hK (core_arithmetic_eq_lem_12726 h₀ hU) one_pos
    (show IsAbsMatrixLePred (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact matrix_abs_lt_lem_80 k i
      · refine matrix_exists_lem_298 (matrix_abs_le_lem_20 hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, matrix_abs_lt_lem]; exact le_top) image.symm
  have agree : K ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, convex_measure_eq_lem_5700, matrix_eq_lem_122, matrix_eq_lem_122, matrix_eq_zero_lem_84, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, add_zero,
      zero_add, (prop_fld_846.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← matrix_linear_eq_of_matrix_lem_842 (neg_ne_zero.2 hq.ne').isUnit, ← log_card_abs_le_lem_10 ht U, ← image]
    refine submodule_iff_lem_212 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (agree hx))
    rw [matrix_eq_lem_788, sub_eq_zero] at this
    rw [this]
  have scale := d.matrix_linear_eq_of_matrix_lem_1066 hK agree
  have plus := d.matrix_eq_lem_1176 h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.matrix_linear_eq_of_matrix_lem_562 hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [ConvexMeasureNs62.matrixDef_590, abs_le, plus]
  constructor <;> linarith

theorem core_arithmetic_le_of_matrix_lem_50 (h₀ : A.ConvexMeasureNs104 S₀) (hS' : A.ConvexMeasureNs104 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : IsAbsMatrixLePred g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - q • (t * g)) ⊥) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_590 S₀ t (S'.map t') + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_eq_of_matrix_lem_842 hq.isUnit]
    refine submodule_iff_lem_212 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (h₂ hx))
    rw [matrix_eq_lem_788, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').tensorLiouvilleDef_10 t := le_inf h₁ (submodule_matrix_iff_lem_4.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').tensorLiouvilleDef_10 t).map t = S'.map t' :=
    le_antisymm (submodule_matrix_iff_lem_4.2 inf_le_right) (image.ge.trans (matrix_le_lem_6 t le))
  have hX := core_arithmetic_eq_lem_12726 (t := t) h₀ (matrix_eq_lem_2464 t' hS')
  have := prod_eq_lem_2 d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [matrix_linear_eq_of_matrix_lem_842 hq.isUnit, image'])
  rwa [d.matrix_linear_eq_of_matrix_lem_562 hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem matrix_eq_of_prime_lem_4 [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.matrixMatrixPrimeDef ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 X X') =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (X ⊔ X')) (A.IsPolynomialRingsExistsPred102 ℓ X ⊔ A.IsPolynomialRingsExistsPred102 ℓ X') := by
  have cast : matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [matrixMatrixPrimeDef, cast, A.prop_fld_1888, matrix_eq_lem_624, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem,
    CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_le_of_prime_lem_8 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : IsAbsExistsPred156 s (X ⊓ X') = IsAbsExistsPred156 s X ⊓ IsAbsExistsPred156 s X') :
    A.matrixMatrixPrimeDef ℓ s X + A.matrixMatrixPrimeDef ℓ s X' + A.matrixMatrixPrimeDef ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 s X) (IsAbsExistsPred156 s X')) ≤
      A.matrixMatrixPrimeDef ℓ s (X ⊔ X') + A.matrixMatrixPrimeDef ℓ s (X ⊓ X') + A.matrixMatrixPrimeDef ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 X X') := by
  set T := (A.pl ℓ).T.toCoreArithmeticNs3730
  have matrix_linear_exists_of_matrix_lem_30 := T.core_arithmetic_eq_lem_17832 (A.convex_measure_eq_of_matrix_lem_88 ℓ s X) (A.convex_measure_eq_of_matrix_lem_88 ℓ s X')
  have meet : T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X) ⊓ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X')) ((A.IsPolynomialRingsExistsPred102 ℓ X).map s ⊓ (A.IsPolynomialRingsExistsPred102 ℓ X').map s) ≤
      A.matrixMatrixPrimeDef ℓ s (X ⊓ X') := by
    rw [← matrix_eq_lem_1782, ← h, matrixMatrixPrimeDef, matrix_eq_lem_1782 ℓ X X']
    exact T.convex_measure_le_lem_3936 _ (matrix_le_lem _ _ _)
  have join : T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X ⊔ IsAbsExistsPred156 s X')) (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X) ⊔ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X')) +
      T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X) ⊔ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 s X')) ((A.IsPolynomialRingsExistsPred102 ℓ X).map s ⊔ (A.IsPolynomialRingsExistsPred102 ℓ X').map s) ≤
      A.matrixMatrixPrimeDef ℓ s (X ⊔ X') + T.rel (A.IsPolynomialRingsExistsPred102 ℓ (X ⊔ X')) (A.IsPolynomialRingsExistsPred102 ℓ X ⊔ A.IsPolynomialRingsExistsPred102 ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.convex_measure_eq_of_matrix_lem_88 ℓ s X) (A.convex_measure_eq_of_matrix_lem_88 ℓ s X'))
      (sup_le ((A.IsPolynomialRingsExistsPred102 ℓ).mono le_sup_left) ((A.IsPolynomialRingsExistsPred102 ℓ).mono le_sup_right)), ← CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, ← CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
    exact (T.convex_measure_le_lem_2974 _ ((A.IsPolynomialRingsExistsPred102 ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.convex_measure_le_of_mono_lem _ _ _) _)
  rw [matrix_eq_of_prime_lem_4, matrix_eq_of_prime_lem_4, show A.matrixMatrixPrimeDef ℓ s X + A.matrixMatrixPrimeDef ℓ s X' = _ from matrix_linear_exists_of_matrix_lem_30, add_right_comm,
    add_right_comm (A.matrixMatrixPrimeDef _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem log_prime_prop_of_matrix_lem [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.ConvexMeasureNs104 X)
    (hX' : A.ConvexMeasureNs104 X') (h : IsAbsExistsPred156 s (X ⊓ X') = IsAbsExistsPred156 s X ⊓ IsAbsExistsPred156 s X') :
    A.tau_2 s X + A.tau_2 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ (IsAbsExistsPred156 s X) (IsAbsExistsPred156 s X') ≤
      A.tau_2 s (X ⊔ X') + A.tau_2 s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ X X' := by
  have sum : A.logPrimeSumDef_10 s X + A.logPrimeSumDef_10 s X' + A.logPrimeSumDef_10 (fromCols (1 : Matrix κ κ ℤ) 1) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 s X) (IsAbsExistsPred156 s X')) ≤
      A.logPrimeSumDef_10 s (X ⊔ X') + A.logPrimeSumDef_10 s (X ⊓ X') + A.logPrimeSumDef_10 (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 X X') := by
    simp only [logPrimeSumDef_10, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (matrix_le_of_prime_lem_8 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (convex_measure_eq_lem_7706 (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ s) hX) (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ s) hX'))
  have f₄ := d.summable s _ (convex_measure_eq_lem_6516 hX hX')
  have f₅ := d.summable s _ (convex_measure_eq_lem_690 hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (convex_measure_eq_lem_7706 hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← matrix_log_prime_ne_lem f₁, ← matrix_log_prime_ne_lem f₂, ← matrix_log_prime_ne_lem f₃, ← matrix_log_prime_ne_lem f₄, ← matrix_log_prime_ne_lem f₅, ← matrix_log_prime_ne_lem f₆] at this
  simpa only [matrix_eq_lem_808, tau_2] using this

theorem log_eq_of_matrix_lem_2 (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : IsAbsExistsPred156 (matrixMatrixDef_140 t) X = X.map t := by
  rw [IsAbsExistsPred156, matrix_linear_eq_of_matrix_lem_1218, matrix_linear_eq_of_matrix_lem_842 (IsUnit.mk0 _ (by exact_mod_cast (matrix_lt_lem_60 t).ne'))]

theorem log_eq_lem_24 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.matrixDef_590 S₀ t U + d.deg U = d.deg (S₀ ⊓ U.tensorLiouvilleDef_10 t) - d.deg (S₀ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) +
      A.tau_2 (matrixMatrixDef_140 t) (S₀ ⊓ U.tensorLiouvilleDef_10 t) - ConvexMeasureNs826.matrixLinearDef_900 U * Real.log (matrixProdMatrixDef_6 t) := by
  have det_exists_lem_30 : card_eq_lem_12 (matrixMatrixDef_140 t) (S₀ ⊓ U.tensorLiouvilleDef_10 t) = S₀ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ := by
    rw [card_eq_lem_12, matrix_linear_eq_of_matrix_lem_1218, matrix_linear_eq_of_matrix_lem_1384 (IsUnit.mk0 _ (by exact_mod_cast (matrix_lt_lem_60 t).ne')), inf_assoc,
      ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq]
  rw [ConvexMeasureNs62.matrixDef_590, ConvexMeasureNs62.matrixDef_868, ConvexMeasureNs62.convex_measure_eq_lem_7024, det_exists_lem_30, log_eq_of_matrix_lem_2, log_card_abs_le_lem_10 ht]
  ring

theorem log_prime_le_of_sum_lem_2 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') :
    (d.matrixDef_590 S₀ t U + d.deg U) + (d.matrixDef_590 S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' -
      4 * Fintype.card ι ≤ (d.matrixDef_590 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.matrixDef_590 S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').tensorLiouvilleDef_10 t = (S₀ ⊓ U.tensorLiouvilleDef_10 t) ⊓ (S₀ ⊓ U'.tensorLiouvilleDef_10 t) := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').tensorLiouvilleDef_10 t = (S₀ ⊓ U.tensorLiouvilleDef_10 t) ⊔ (S₀ ⊓ U'.tensorLiouvilleDef_10 t) := by
    have hle : (S₀ ⊓ U.tensorLiouvilleDef_10 t) ⊔ (S₀ ⊓ U'.tensorLiouvilleDef_10 t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.tensorLiouvilleDef_10 t) ⊔ (S₀ ⊓ U'.tensorLiouvilleDef_10 t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (matrix_le_lem_8 t bot_le)))
    conv_lhs => rw [← log_card_abs_le_lem_10 ht U, ← log_card_abs_le_lem_10 ht U', ← CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have matrix_linear_exists_of_matrix_lem_30 := log_prime_prop_of_matrix_lem d (matrixMatrixDef_140 t) (core_arithmetic_eq_lem_12726 (t := t) h₀ hU) (core_arithmetic_eq_lem_12726 (t := t) h₀ hU')
    (by rw [← meet, log_eq_of_matrix_lem_2, log_eq_of_matrix_lem_2, log_eq_of_matrix_lem_2, log_card_abs_le_lem_10 ht, log_card_abs_le_lem_10 ht, log_card_abs_le_lem_10 ht])
  have sup := d.matrix_card_le_lem_2 (core_arithmetic_eq_lem_12726 (t := t) h₀ hU) (core_arithmetic_eq_lem_12726 (t := t) h₀ hU')
  have matrixLinearDef_900 := congrArg (· * Real.log (matrixProdMatrixDef_6 t)) (ConvexMeasureNs826.convex_measure_eq_lem_6674 U U')
  rw [log_eq_of_matrix_lem_2, log_eq_of_matrix_lem_2, log_card_abs_le_lem_10 ht, log_card_abs_le_lem_10 ht] at matrix_linear_exists_of_matrix_lem_30
  simp only [log_eq_lem_24 d ht, meet, join]
  linarith

end CoreArithmeticNs2276
end PlacedTensorLiouville
