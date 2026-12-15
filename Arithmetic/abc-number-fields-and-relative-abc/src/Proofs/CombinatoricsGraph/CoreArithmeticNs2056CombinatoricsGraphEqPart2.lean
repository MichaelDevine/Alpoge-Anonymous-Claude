import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Matrix

private theorem combinatorics_graph_eq_of_matrix_lem_76 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrix_eq_lem_2170 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matrixMatrixDef_262 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem matrix_le_lem_258 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 F) t) = matrixMatrixDef_262 F t := by
  ext k i
  simp [matrixLinearDef_18, matrixMatrixDef_262]

variable {A₀ : MatrixLinearNs110} {F : Type} [Field F] [NumberField F]

private theorem matrix_le_lem_216 (B : CoreArithmeticNs2482 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.tau_2 t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem core_arithmetic_le_of_matrix_lem_40 (B : CoreArithmeticNs2482 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 F t)) :=
  calc (B.IsPolynomialRingsExistsPred102 ℓ S).map t = B.op ℓ (matrixMatrixDef_262 (𝓞 F) t) (B.IsPolynomialRingsExistsPred102 ℓ S) := (B.matrix_eq_fld_2 ℓ t _).symm
    _ ≤ B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 F) t))) := B.matrix_fld_12 ℓ _ S
    _ = B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 F t)) := by rw [matrix_le_lem_258]

private theorem core_arithmetic_le_of_matrix_prime_lem_10 (B : CoreArithmeticNs2482 A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 F u)) ≤ (B.IsPolynomialRingsExistsPred102 ℓ S).map u := by
  have h := core_arithmetic_le_of_matrix_lem_40 B ℓ v (S.map (matrixMatrixDef_262 F u))
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← combinatorics_graph_eq_of_matrix_lem_76, hvu, matrix_eq_lem_2170, CoreArithmeticNs170.Sub.matrix_eq_lem] at h
  calc B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 F u)) = ((B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 F u))).map v).map u := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, huv, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ (B.IsPolynomialRingsExistsPred102 ℓ S).map u := CoreArithmeticNs170.Sub.matrix_le_lem_6 u h

private def wittSubspaceDef_454 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def IsMvpolyPolyLtPred6 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem combinatorics_graph_eq_lem_506 : IsMvpolyPolyLtPred6 * wittSubspaceDef_454 = 1 := by
  simp [wittSubspaceDef_454, IsMvpolyPolyLtPred6, fromBlocks_multiply]

private theorem combinatorics_graph_eq_lem_6220 : wittSubspaceDef_454 * IsMvpolyPolyLtPred6 = 1 := by
  simp [wittSubspaceDef_454, IsMvpolyPolyLtPred6, fromBlocks_multiply]

private theorem abs_lt_lem_86 : matrixDef_212 Unit Unit * wittSubspaceDef_454 = fromCols 1 1 := by
  ext k (i | i) <;> simp [wittSubspaceDef_454, mul_apply, matrixDef_212]

private theorem matrix_abs_lt_lem_68 (R : Type) [CommRing R] : matrixMatrixDef_262 R wittSubspaceDef_454 = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [wittSubspaceDef_454, matrixMatrixDef_262]

private theorem matrix_eq_lem_1126 (R : Type) [CommRing R] :
    matrixMatrixDef_262 R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [matrixMatrixDef_262]

private theorem combinatorics_graph_eq_lem_4206 {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    arithmeticAction W (matrixMatrixDef_262 R (matrixDef_774 Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [matrix_sum_iff_lem_12, matrixDef_774, matrixMatrixDef_262]

private theorem combinatorics_graph_eq_lem_5992 (B : CoreArithmeticNs2482 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454)).map (matrixMatrixDef_262 F (matrixDef_212 Unit Unit)) = S ⊔ S' := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← combinatorics_graph_eq_of_matrix_lem_76, abs_lt_lem_86, matrix_eq_lem_1126, CoreArithmeticNs170.Sub.matrix_eq_lem_624,
      CoreArithmeticNs170.Sub.matrix_eq_lem,
    CoreArithmeticNs170.Sub.matrix_eq_lem]

private theorem combinatorics_graph_eq_lem_2534 (B : CoreArithmeticNs2482 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454)).tensorLiouvilleDef_10 (matrixMatrixDef_262 F (matrixDef_774 Unit Unit)) = S ⊓ S' :=
        CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => by
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, combinatorics_graph_eq_lem_4206,
      matrix_abs_lt_lem_68,
    matrix_eq_lem_1444, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem combinatorics_graph_le_of_prime_lem_12 (B : CoreArithmeticNs2482 A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.matrixMatrixPrimeDef ℓ (matrixDef_212 Unit Unit) ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454)) ≠ ∞) :
    B.matrixPrimeDef_8 ℓ S S' ≤ (B.matrixMatrixPrimeDef ℓ (matrixDef_212 Unit Unit) ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454))).toReal := by
  have hle : (B.IsPolynomialRingsExistsPred102 ℓ ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454))).map (matrixDef_212 Unit Unit) ≤
      B.IsPolynomialRingsExistsPred102 ℓ S ⊔ B.IsPolynomialRingsExistsPred102 ℓ S' :=
    calc (B.IsPolynomialRingsExistsPred102 ℓ ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454))).map (matrixDef_212 Unit Unit)
        ≤ ((B.IsPolynomialRingsExistsPred102 ℓ (S.convex_measure_eq_lem_4092 S')).map wittSubspaceDef_454).map (matrixDef_212 Unit Unit) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_of_matrix_prime_lem_10 B ℓ combinatorics_graph_eq_lem_506 combinatorics_graph_eq_lem_6220 _)
      _ = B.IsPolynomialRingsExistsPred102 ℓ S ⊔ B.IsPolynomialRingsExistsPred102 ℓ S' := by
          rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, abs_lt_lem_86, B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem,
              CoreArithmeticNs170.Sub.matrix_eq_lem]
  unfold CoreArithmeticNs2482.matrixMatrixPrimeDef at h ⊢
  rw [combinatorics_graph_eq_lem_5992] at h ⊢
  exact ENNReal.toReal_mono h (CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ hle)

private theorem convex_measure_le_lem_2924 (B : CoreArithmeticNs2482 A₀ F) (S S' : B.M.Sub Unit)
    (h : B.logPrimeSumDef_10 (matrixDef_212 Unit Unit) ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454)) ≠ ∞) :
    B.logPrimeSumDef S S' ≤ B.tau_2 (matrixDef_212 Unit Unit) ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454)) := by
  have fin : ∀ ℓ : Nat.Primes, B.matrixMatrixPrimeDef ℓ (matrixDef_212 Unit Unit)
      ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.matrixMatrixPrimeDef ℓ (matrixDef_212 Unit Unit) ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.matrixPrimeDef_8 ℓ S S' ≤
      Real.log ℓ * (B.matrixMatrixPrimeDef ℓ (matrixDef_212 Unit Unit) ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 F wittSubspaceDef_454))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (combinatorics_graph_le_of_prime_lem_12 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have sum_le_lem_332 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.matrixPrimeDef_8 ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le sum_le_lem_332 hle) hsum

private theorem log_abs_le_lem_24 : matrixMatrixDef_2 wittSubspaceDef_454 ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [wittSubspaceDef_454]

private theorem matrix_log_le_lem : matrixLogPrimeDef wittSubspaceDef_454 ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : wittSubspaceDef_454 = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := CombinatoricsGraphNs838.log_card_le_of_matrix_lem_4 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := CombinatoricsGraphNs838.log_card_le_of_matrix_lem_4 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, CombinatoricsGraphNs838.matrix_log_card_exists_lem]
  exact_mod_cast add_le_add h₁ h₂

theorem combinatorics_graph_eq_lem_3392 : IsConvexMeasureLePred40 := by
  intro A S S' hS hS'
  have hX : A.B.ConvexMeasureNs104 (S.convex_measure_eq_lem_4092 S') := CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hS hS'
  have h_le_hyp_11190 : A.B.ConvexMeasureNs104 ((S.convex_measure_eq_lem_4092 S').map (matrixMatrixDef_262 A.F wittSubspaceDef_454)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hX
  have inj : Function.Injective wittSubspaceDef_454.mulVec := fun x y e => by
    have := congrArg IsMvpolyPolyLtPred6.mulVec e
    simpa [mulVec_mulVec, combinatorics_graph_eq_lem_506] using this
  have h_step_hyp_6472 := A.dg.IsAbsExistsPred156 wittSubspaceDef_454 _ hX inj
  have h_eq_hyp_4572 := A.dg.cut _ h_le_hyp_11190
  rw [combinatorics_graph_eq_lem_5992, combinatorics_graph_eq_lem_2534] at h_eq_hyp_4572
  rw [A.dg.convex_measure_eq_lem_4092 _ _ hS hS'] at h_step_hyp_6472
  have h_eq_hyp_2368 := matrix_le_lem_216 A.B wittSubspaceDef_454 (S.convex_measure_eq_lem_4092 S')
  have h_eq_hyp_4852 := convex_measure_le_lem_2924 A.B S S' (A.dg.summable (matrixDef_212 Unit Unit) _ h_le_hyp_11190)
  have hnorm : Real.log (matrixMatrixDef_2 wittSubspaceDef_454) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast log_abs_le_lem_24)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (ConvexMeasureNs826.matrix_le_lem_220 (S.convex_measure_eq_lem_4092 S')) hnorm
  have hrows := matrix_log_le_lem
  have log_le_lem_474 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have artin_galois_exists_of_prod_lem_2 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have h_log_eq_hyp_28 := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at h_eq_hyp_4572
  simp only [ConvexMeasureReductionNs.deg_ne_lem]
  push_cast at h_eq_hyp_4572
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
