module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexLe4Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem core_arithmetic_eq_of_matrix_lem_40 (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    matrixMatrixDef_262 R (Matrix.fromCols a b) = Matrix.fromCols (matrixMatrixDef_262 R a) (matrixMatrixDef_262 R b) := by
  ext i j
  cases j <;> rfl

theorem witt_subspace_eq_lem_1304 (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : matrixDef_212 ι κ = matrixDef_76 ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [matrixDef_212, matrixDef_76]

theorem matrix_eq_lem_2630 (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    matrixMatrixDef_262 R (matrixDef_212 ι κ) = matrixDef_76 R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [matrixMatrixDef_262, matrixDef_212, matrixDef_76]

theorem matrix_eq_of_prime_lem_8 {A : MatrixLinearNs110} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (Closed2.card_eq_zero_lem_52 (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.coeffAbsSumDef P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem witt_subspace_ne_lem_52 (T : Closed2) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.tensorPower 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (Closed2.card_eq_zero_lem_52 (T := T) (ι := ι)).1.convex_measure_eq_lem_4098 (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.convex_measure_le_lem_2076 hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem witt_subspace_le_of_matrix_prime_lem {A : MatrixLinearNs110} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.artinGaloisDef_56 ((A.IsPolynomialRingsExistsPred102 P S).map t) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P S).map (matrixMatrixDef_262 _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.convex_measure_eq_lem_4092 ⊤ with hS₂
  have h_eq_hyp_1520 : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (Closed2.card_eq_zero_lem_52 (T := T) (ι := κ)).1.1
  have h_step_hyp_6472 : S₂.map (matrixMatrixDef_262 ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro z _
    rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [core_arithmetic_eq_of_matrix_lem_40, matrix_eq_lem_122]
      funext k
      simp only [Pi.add_apply, matrix_sum_iff_lem_12, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ h_eq_hyp_1520, _root_.one_smul]
      · intro b _ hb
        simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have h_eq_zero_hyp_78 : matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have IsConvexMeasureExistsPred82 : (A.red P S₂).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) u) = (A.red P S).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t) := by
    rw [hS₂, A.matrix_linear_eq_of_finrank_lem_2, MatrixLinearNs110.witt_subspace_eq_lem_2762, hu, core_arithmetic_eq_of_matrix_lem_40, h_eq_zero_hyp_78, CoreArithmeticNs170.Sub.matrix_eq_lem_624,
      CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54, sup_bot_eq]
  have h_eq_hyp_3340 : (A.IsPolynomialRingsExistsPred102 P S₂).map u = (A.IsPolynomialRingsExistsPred102 P S).map t ⊔ T.tensorPower 1 (T.o.pow κ) := by
    rw [hS₂, A.prop_fld_1888, MatrixLinearNs110.core_arithmetic_eq_lem_14748, hu, CoreArithmeticNs170.Sub.matrix_eq_lem_624, matrix_eq_of_prime_lem_8]
  have key := (A.convex_measure_le_of_matrix_lem_34 P u S₂).2
  rw [h_step_hyp_6472, MatrixLinearNs110.witt_subspace_eq_lem_2762, MatrixLinearNs110.core_arithmetic_eq_lem_14748, IsConvexMeasureExistsPred82, h_eq_hyp_3340] at key
  set Y := (A.IsPolynomialRingsExistsPred102 P S).map t with h_step_hyp_54166
  set Z := (A.red P S).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t) with h_step_hyp_32496
  set h_eq_hyp_7588 := T.tensorPower 1 (T.o.pow κ) with h_step_hyp_21618
  have hY : Y ≤ T.o.pow κ := ConvexMeasureNs56.core_arithmetic_le_of_matrix_lem_12 t (A.prop_fld_224 P S).1.2.1
  have hπ : h_eq_hyp_7588 ≤ T.o.pow κ := T.polynomial_rings_le_lem_388 1 zero_le_one _ hmem
  have val_fld_5822 : T.rel (T.o.pow κ) h_eq_hyp_7588 = T.rel (T.o.pow κ) (Y ⊔ h_eq_hyp_7588) + T.rel Y h_eq_hyp_7588 := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.matrix_linear_eq_lem_12718]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) h_eq_hyp_7588 ≠ ⊤ := witt_subspace_ne_lem_52 T (le_refl (T.o.pow κ))
  have h_le_hyp_7034 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) h_eq_hyp_7588 := by
    have e1 : ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.artinGaloisDef_56 (T.o.pow κ) := by
      rw [← MatrixLinearNs110.witt_subspace_eq_lem_2762 P (A := A) (ι := κ), A.convex_measure_eq_lem_6836, ← (A.prop_fld_224 P ⊤).2, MatrixLinearNs110.core_arithmetic_eq_lem_14748]
    have f1 := ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ h_eq_hyp_7588) ≠ ⊤ := ne_top_of_le_ne_top f2 (val_fld_5822 ▸ le_self_add)
  have hle : T.rel Y h_eq_hyp_7588 ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ h_eq_hyp_7588) + T.rel Y h_eq_hyp_7588 ≤ T.rel (T.o.pow κ) (Y ⊔ h_eq_hyp_7588) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ h_eq_hyp_7588) + T.rel Y h_eq_hyp_7588 = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← val_fld_5822, ← h_le_hyp_7034, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ h_eq_hyp_7588) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) hle

theorem witt_subspace_le_of_matrix_prime_lem_2 {A : MatrixLinearNs110} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow κ)).tensorLiouvilleDef_10 t := by
  rw [matrix_eq_of_prime_lem_8, matrix_eq_of_prime_lem_8, ← CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (ConvexMeasureNs56.core_arithmetic_le_of_matrix_lem_12 t le_rfl)

theorem witt_subspace_eq_of_matrix_lem_46 {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.ConvexMeasureNs26 X)
    (t : Matrix κ ι ℤ) (hπ : T.tensorPower 1 (T.o.pow ι) ≤ (T.tensorPower 1 (T.o.pow κ)).tensorLiouvilleDef_10 t) :
    T.artinGaloisDef_56 X = T.artinGaloisDef_56 (X.map t) + T.artinGaloisDef_56 (X ⊓ (T.tensorPower 1 (T.o.pow κ)).tensorLiouvilleDef_10 t) := by
  set h_eq_hyp_7450 := T.tensorPower 1 (T.o.pow ι) with h_step_hyp_33522
  set h_eq_hyp_2482 := T.tensorPower 1 (T.o.pow κ) with h_lt_hyp_1518
  set W := X ⊓ h_eq_hyp_2482.tensorLiouvilleDef_10 t with hW
  have h1 : X ⊓ h_eq_hyp_7450 ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X h_eq_hyp_7450 = T.rel (X.map t) h_eq_hyp_2482 + T.rel W h_eq_hyp_7450 := by
    rw [← T.prop_fld_2318 X h_eq_hyp_7450, T.rel_add h1 h2, T.prop_fld_2318 X, T.matrix_linear_eq_of_matrix_lem_10]
    congr 1
    apply T.matrix_linear_le_lem_34
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X h_eq_hyp_7450 ≠ ⊤ := witt_subspace_ne_lem_52 T hX.2.1
  have ha : T.rel (X.map t) h_eq_hyp_2482 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W h_eq_hyp_7450 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X h_eq_hyp_7450).toReal = (T.rel (X.map t) h_eq_hyp_2482).toReal + (T.rel W h_eq_hyp_7450).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem witt_subspace_le_of_matrix_prime_lem_6 {A : MatrixLinearNs110} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.artinGaloisDef_56 (A.IsPolynomialRingsExistsPred102 P S ⊓ ((A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow κ)).tensorLiouvilleDef_10 t) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) (A.red P S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.convex_measure_eq_lem_4092 ⊤ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ u') ⊥ with hK
  have hA := witt_subspace_le_of_matrix_prime_lem P (matrixDef_212 ι κ) K
  have h_step_hyp_33002 : A.IsPolynomialRingsExistsPred102 P K = (A.IsPolynomialRingsExistsPred102 P S).convex_measure_eq_lem_4092 (T.o.pow κ) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 u' ⊥ := by
    rw [hK, show S.convex_measure_eq_lem_4092 ⊤ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ u') ⊥ = MatrixLinearNs110.card_eq_lem_12 u' (S.convex_measure_eq_lem_4092 ⊤) from rfl,
      MatrixLinearNs110.core_arithmetic_eq_of_matrix_lem_190 P u' _, A.prop_fld_1888, MatrixLinearNs110.core_arithmetic_eq_lem_14748]
  have h1 : A.IsPolynomialRingsExistsPred102 P S ⊓ (T.tensorPower 1 (T.o.pow κ)).tensorLiouvilleDef_10 t ≤ (A.IsPolynomialRingsExistsPred102 P K).map (matrixDef_212 ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [h_step_hyp_33002, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    have h_step_hyp_58126 : x ∈ (A.IsPolynomialRingsExistsPred102 P S).1 := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_left hx
    have hxt : x ∈ ((T.tensorPower 1 (T.o.pow κ)).tensorLiouvilleDef_10 t).1 := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_right hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_of_prime_lem_8, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.IsPolynomialRingsExistsPred102 P S).convex_measure_eq_lem_4092 (T.o.pow κ)).1 := by
        rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
        exact ⟨h_step_hyp_58126, hy⟩
      have matrix_linear_eq_zero_lem_508 : Sum.elim x y ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 u' (⊥ : T.Sub κ)).1 := by
        rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122]
        show arithmeticAction T.W t x + arithmeticAction T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [polynomial_rings_eq_lem_5172, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22]
      exact ⟨hm1, matrix_linear_eq_zero_lem_508⟩
    · rw [witt_subspace_eq_lem_1304, core_arithmetic_iff_lem_188]
      rfl
  have h2 : (A.red P K).map (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixDef_212 ι κ)) ≤
      A.red P S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t) ⊥ := by
    have hK' := MatrixLinearNs110.witt_subspace_le_of_matrix_lem_26 P u' (S.convex_measure_eq_lem_4092 ⊤) ⊥
    rw [A.matrix_linear_eq_of_finrank_lem_2, MatrixLinearNs110.witt_subspace_eq_lem_2762, MatrixLinearNs110.matrix_le_lem_152] at hK'
    refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hK').trans ?_
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have matrix_linear_eq_lem_13028 : z ∈ ((A.red P S).convex_measure_eq_lem_4092 ⊤).1 := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_left hz
    have hz2 : z ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) u') ⊥).1 := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_right hz
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22]
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at matrix_linear_eq_lem_13028
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_of_matrix_lem_40, matrix_eq_lem_122] at hz2
    have hpr : arithmeticAction (A.res P).M.W (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (matrixDef_212 ι κ)) z = fun i => z (.inl i) := by
      rw [matrix_eq_lem_2630, core_arithmetic_iff_lem_188]
    rw [hpr]
    have h0 : matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, matrix_eq_zero_lem_84, add_zero] at hz2
    have matrix_linear_eq_zero_lem_508 : (fun i => z (.inl i)) ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
      exact hz2
    exact ⟨matrix_linear_eq_lem_13028.1, matrix_linear_eq_zero_lem_508⟩
  have hW : T.artinGaloisDef_56 (A.IsPolynomialRingsExistsPred102 P S ⊓ (T.tensorPower 1 (T.o.pow κ)).tensorLiouvilleDef_10 t) ≤ T.artinGaloisDef_56 ((A.IsPolynomialRingsExistsPred102 P K).map (matrixDef_212 ι κ)) :=
    ENNReal.toReal_mono (witt_subspace_ne_lem_52 T (ConvexMeasureNs56.core_arithmetic_le_of_matrix_lem_12 _ (A.prop_fld_224 P K).1.2.1))
      (T.convex_measure_le_lem_2076 h1 _)
  exact hW.trans (hA.trans ((ConvexMeasureNs826.tendsto_mono_exists_lem_2 (M := (A.res P).M)).monotone h2))

theorem witt_subspace_prop_of_matrix_prime_lem_4 {A : MatrixLinearNs110} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P S).map (matrixMatrixDef_262 _ t)) = (A.pl P).T.artinGaloisDef_56 ((A.IsPolynomialRingsExistsPred102 P S).map t) := by
  apply le_antisymm
  · have hsplit := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := (A.res P).M) (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t) (A.red P S)
    have hrk := witt_subspace_eq_of_matrix_lem_46 (A.prop_fld_224 P S).1 t (witt_subspace_le_of_matrix_prime_lem_2 P t)
    have hk := witt_subspace_le_of_matrix_prime_lem_6 P t S
    have hlg : ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) (A.red P S) = (A.pl P).T.artinGaloisDef_56 (A.IsPolynomialRingsExistsPred102 P S) := by
      rw [A.convex_measure_eq_lem_6836, (A.prop_fld_224 P S).2]
    linarith
  · exact witt_subspace_le_of_matrix_prime_lem P t S

end AnalyticZeroFree
