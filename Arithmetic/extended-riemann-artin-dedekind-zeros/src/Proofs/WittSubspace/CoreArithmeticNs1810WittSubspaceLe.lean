module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.WittSubspace.MatrixLinearNs544PadicEqPrime
public import Proofs.WittSubspace.CoreArithmeticNs1216MatrixEq1088Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial
open scoped ENNReal

variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem witt_subspace_le_of_matrix_prime_lem_8 (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.matrixMatrixPrimeDef ℓ P S' ≤ A.matrixMatrixPrimeDef ℓ P S := by
  classical
  have det_exists_lem_30 : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ P) ⊥ = ⊥ := by
    have hb : A.IsPolynomialRingsExistsPred102 ℓ (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ P) ⊥) = ⊥ := by
      rw [MatrixLinearNs110.core_arithmetic_eq_of_matrix_lem_190 ℓ P S]
      exact PlacedTensorLiouville.CoreArithmeticNs1216.witt_subspace_eq_of_matrix_inj_lem_6 A ℓ hP (A.prop_fld_224 ℓ S).1.1
    have hlg : ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ P) ⊥) = 0 := by
      rw [← (A.prop_fld_224 ℓ _).2, hb]
      exact ((A.pl ℓ).T.convex_measure_eq_zero_lem_876 (ι := ι)).2
    by_contra coeff_ne_zero_of_val_lem
    have hlt := ConvexMeasureNs826.tendsto_mono_exists_lem_2 (bot_lt_iff_ne_bot.mpr coeff_ne_zero_of_val_lem)
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, det_exists_lem_30, sup_bot_eq]
  have key : (A.IsPolynomialRingsExistsPred102 ℓ S).map P ⊓ A.IsPolynomialRingsExistsPred102 ℓ (S'.map (matrixMatrixDef_262 ℚ P)) = (A.IsPolynomialRingsExistsPred102 ℓ S').map P := by
    rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, ← A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ P S (S'.map (matrixMatrixDef_262 ℚ P)), CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, hS]
  have hm : A.IsPolynomialRingsExistsPred102 ℓ (S'.map (matrixMatrixDef_262 ℚ P)) ≤ A.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 ℚ P)) :=
    (A.IsPolynomialRingsExistsPred102 ℓ).monotone (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h)
  have hle := CoreArithmeticNs3730.convex_measure_le_lem_3536 _ (A.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 ℚ P))) ((A.IsPolynomialRingsExistsPred102 ℓ S).map P)
    (A.IsPolynomialRingsExistsPred102 ℓ (S'.map (matrixMatrixDef_262 ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem padic_val_coeff_eq_of_poly_prime_lem_2 (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (matrix_eq_zero_lem_168 : (J.map (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * ConvexMeasureNs826.matrixLinearDef_900 J) :=
  Loc.MatrixLinearNs544.padic_val_coeff_eq_of_poly_prime_lem ℓ matrix_eq_zero_lem_168 hf

theorem witt_subspace_le_lem_350 (T : Closed2) {I J : T.Sub ι} (hI : I ∈ T.C ι) (matrix_eq_zero_lem_168 : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.tensorPower e J) ≤ e * T.rel J (I ⊔ T.tensorPower 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.convex_measure_mem_lem_46 matrix_eq_zero_lem_168, sup_eq_right.mpr h]
    exact T.convex_measure_eq_zero_lem_766 le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.tensorPower ((n : ℝ) + 1) J ≤ I ⊔ T.tensorPower (n : ℝ) J :=
      sup_le_sup_left (T.convex_measure_le_lem_3892 (by linarith) matrix_eq_zero_lem_168) I
    have h_le_hyp_12792 : I ⊔ T.tensorPower (n : ℝ) J ≤ J := sup_le h (T.polynomial_rings_le_lem_388 _ (Nat.cast_nonneg n) J matrix_eq_zero_lem_168)
    rw [T.rel_add hle h_le_hyp_12792]
    have e1 : T.rel (I ⊔ T.tensorPower (n : ℝ) J) (I ⊔ T.tensorPower ((n : ℝ) + 1) J) =
        T.rel (T.tensorPower (n : ℝ) J) (I ⊔ T.tensorPower ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.tensorPower (n : ℝ) J) (I ⊔ T.tensorPower ((n : ℝ) + 1) J)
      rw [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have h_eq_hyp_6708 : T.tensorPower (n : ℝ) (I ⊔ T.tensorPower 1 J) ≤ I ⊔ T.tensorPower ((n : ℝ) + 1) J := by
      rw [T.convex_measure_eq_lem_2176 _ hI (T.submodule_lt_lem_10 1 J matrix_eq_zero_lem_168), ← T.core_arithmetic_eq_lem_15122 _ _ matrix_eq_zero_lem_168]
      exact sup_le_sup_right (T.polynomial_rings_le_lem_388 _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.tensorPower (n : ℝ) J) (I ⊔ T.tensorPower ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.tensorPower 1 J) := by
      rw [e1, ← T.convex_measure_eq_lem_4098 (n : ℝ) matrix_eq_zero_lem_168 (Sublattice.sup_mem hI (T.submodule_lt_lem_10 1 J matrix_eq_zero_lem_168))]
      calc T.rel (T.tensorPower (n : ℝ) J) (I ⊔ T.tensorPower ((n : ℝ) + 1) J)
          ≤ T.rel (T.tensorPower (n : ℝ) J) (T.tensorPower (n : ℝ) (I ⊔ T.tensorPower 1 J)) +
            T.rel (T.tensorPower (n : ℝ) (I ⊔ T.tensorPower 1 J)) (I ⊔ T.tensorPower ((n : ℝ) + 1) J) := CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
        _ = T.rel (T.tensorPower (n : ℝ) J) (T.tensorPower (n : ℝ) (I ⊔ T.tensorPower 1 J)) := by rw [T.convex_measure_eq_zero_lem_766 h_eq_hyp_6708, add_zero]
    calc T.rel J (I ⊔ T.tensorPower (n : ℝ) J) + T.rel (I ⊔ T.tensorPower (n : ℝ) J) (I ⊔ T.tensorPower ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.tensorPower 1 J) + T.rel J (I ⊔ T.tensorPower 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.tensorPower 1 J) := by ring

theorem witt_subspace_eq_lem_1700 (T : Closed2) {I J : T.Sub ι} (hI : T.ConvexMeasureNs26 I) (matrix_eq_zero_lem_168 : T.ConvexMeasureNs26 J) (h : I ≤ J) :
    T.rel J (I ⊔ T.tensorPower 1 J) = ENNReal.ofReal (T.artinGaloisDef_56 J - T.artinGaloisDef_56 I) := by
  classical
  have hJ1 := matrix_eq_zero_lem_168.convex_measure_eq_lem_4098 (t := 1) zero_le_one
  have hI1 := hI.convex_measure_eq_lem_4098 (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have matrix_linear_le_lem_250 := T.rel_add (le_sup_right : T.tensorPower 1 J ≤ I ⊔ T.tensorPower 1 J) (sup_le h (T.polynomial_rings_le_lem_388 1 zero_le_one J matrix_eq_zero_lem_168.1))
  have e2 : T.rel (I ⊔ T.tensorPower 1 J) (T.tensorPower 1 J) = T.rel I (T.tensorPower 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.tensorPower 1 J)
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at e0
    rw [e0, ← T.prop_fld_2318 I (T.tensorPower 1 J)]
    congr 1
    rw [← matrix_eq_zero_lem_168.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at matrix_linear_le_lem_250
  have hrk : 0 ≤ T.artinGaloisDef_56 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, matrix_linear_le_lem_250, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem witt_subspace_eq_lem_90 (T : Closed2) {I J : T.Sub ι} (hI : I ∈ T.C ι) (matrix_eq_zero_lem_168 : T.ConvexMeasureNs26 J) (h : I ≤ J) :
    T.rel J (I ⊔ T.tensorPower 1 J) = ENNReal.ofReal (T.artinGaloisDef_56 J - T.artinGaloisDef_56 I) := by
  classical
  have hJ1 := matrix_eq_zero_lem_168.convex_measure_eq_lem_4098 (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have matrix_linear_le_lem_250 := T.rel_add (le_sup_right : T.tensorPower 1 J ≤ I ⊔ T.tensorPower 1 J) (sup_le h (T.polynomial_rings_le_lem_388 1 zero_le_one J matrix_eq_zero_lem_168.1))
  have e2 : T.rel (I ⊔ T.tensorPower 1 J) (T.tensorPower 1 J) = T.rel I (T.tensorPower 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.tensorPower 1 J)
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at e0
    rw [e0, ← T.prop_fld_2318 I (T.tensorPower 1 J), ← T.prop_fld_2318 I (T.tensorPower 1 (T.o.pow ι))]
    congr 1
    rw [← matrix_eq_zero_lem_168.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at matrix_linear_le_lem_250
  have coeff_ne_zero_of_val_lem : T.rel I (T.tensorPower 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (matrix_linear_le_lem_250.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.artinGaloisDef_56 I) = T.rel I (T.tensorPower 1 (T.o.pow ι)) := ENNReal.ofReal_toReal coeff_ne_zero_of_val_lem
  have h_le_hyp_6704 : 0 ≤ T.artinGaloisDef_56 I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ h_le_hyp_6704, matrix_linear_le_lem_250, hrk, ENNReal.add_sub_cancel_right coeff_ne_zero_of_val_lem]

theorem poly_coeff_prod_eq_zero_lem {σ : Type} [Fintype σ] (mvpoly_poly_det_exists_lem_2 : σ → ℤ) (hd : ∀ s, mvpoly_poly_det_exists_lem_2 s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, mvpoly_poly_det_exists_lem_2 s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) ^ n s) ∣ q (Polynomial.C (mvpoly_poly_det_exists_lem_2 s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) ^ n s) ∣
      q (Polynomial.C (∏ s, mvpoly_poly_det_exists_lem_2 s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, mvpoly_poly_det_exists_lem_2 s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem core_arithmetic_eq_of_matrix_lem_782 (T : Closed2) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) := by
  classical
  have hKA : A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥ ≤ A' := inf_le_left
  have absDef_164 : A' ⊓ (B ⊔ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) = B ⊔ (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, sup_eq_left.mpr h, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem] at e0
    rw [e0, ← T.prop_fld_2318 A' (B ⊔ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥), absDef_164]
  have h2 : T.rel (B ⊔ (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥)) B =
      T.rel (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) B
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, sup_comm] at e0
    rw [e0, ← T.prop_fld_2318 (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) B, ← T.prop_fld_2318 (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r ⊥)) (sup_le h hKA), h1, h2]

end ArtinDedekindLSeries.CoreArithmeticNs1810
