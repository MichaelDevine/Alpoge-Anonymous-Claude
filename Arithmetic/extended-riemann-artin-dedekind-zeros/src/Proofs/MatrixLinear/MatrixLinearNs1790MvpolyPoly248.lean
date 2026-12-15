module

public import Proofs.CombinatoricsGraph.MatrixLinearNs1790MatrixLtPred32
public import Proofs.WittSubspace.CoreArithmeticNs1810PolyPadicPrime
public import Proofs.MatrixLinear.CoreArithmeticNs1810PolyEq104

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1790

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def mvpolyPolyDef_248 (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem poly_eq_lem_338 {m i : ℕ} (hmi : m + i = 2 * F.MatrixLinearNs1918) (v : Fin k) :
    matrixCoeffDef_6 ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.MatrixLinearNs1918) * mvpolyPolyDef_248 F m i v =
      IsCoreArithmeticExistsPred526 ℤ (fun r : Fin (2 * F.MatrixLinearNs1918) => (r, v)) * IsMatrixLePred10 F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, matrixCoeffDef_6, mvpolyPolyDef_248, IsCoreArithmeticExistsPred526, IsMatrixLePred10, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem poly_matrix_eq_lem (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.MatrixLinearNs1918) (v : Fin k) :
    matrixCoeffDef_6 (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * mvpolyPolyDef_248 F m i v) =
      Matrix.of fun j p => IsPolyMatrixCoeffLePred F b m (j, v) p := by
  have primeSpectrumIdealPrimeDef : trunc ℤ b i * mvpolyPolyDef_248 F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.MatrixLinearNs1918) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, mvpolyPolyDef_248, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [primeSpectrumIdealPrimeDef]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, matrixCoeffDef_6, IsPolyMatrixCoeffLePred, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.MatrixLinearNs1918 - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem matrix_lt_lem_122 (b i : ℕ) : matrixMatrixDef_262 ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [matrixMatrixDef_262, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_linear_eq_lem_5248 {ι κ : Type} [DecidableEq ι] (f : κ → ι) : matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℚ f := by
  ext a j
  simp only [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, Matrix.map_apply]
  split_ifs <;> simp

theorem poly_eq_lem_246 (m i e : ℕ) :
    matrixMatrixDef_262 ℚ (matrixCoeffDef_6 ((Polynomial.X : ℤ[X]) ^ m) i e) = matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  rfl

theorem matrix_linear_le_of_prime_lem_22 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918)
    {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) {t : ℕ} (ht : t < 2 * F.MatrixLinearNs1918 / b) :
    (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred32 F (t * b)) ⊥).map (IsPolyMatrixCoeffLePred F b (t * b)) ≤
      F.IsPolyPadicValPrimeExistsPred ℓ (B (2 * F.MatrixLinearNs1918 - t * b)) b (2 * F.MatrixLinearNs1918 - t * b) := by
  have hm : t * b + b ≤ 2 * F.MatrixLinearNs1918 := by
    have h1 : t + 1 ≤ 2 * F.MatrixLinearNs1918 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.MatrixLinearNs1918 := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.MatrixLinearNs1918 - t * b) = 2 * F.MatrixLinearNs1918 := by omega
  have h_integrable_hyp_56 : 2 * F.MatrixLinearNs1918 - (2 * F.MatrixLinearNs1918 - t * b) = t * b := by omega
  have h_step_hyp_24042 : 2 * F.MatrixLinearNs1918 - t * b ∈ matrixDef_852 F.MatrixLinearNs1918 b := by
    unfold matrixDef_852
    rw [Finset.mem_image]
    refine ⟨2 * F.MatrixLinearNs1918 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel h_step_hyp_29220]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have h_step_hyp_60428 : IsMatrixLePred10 F (t * b) = 1 - IsMatrixLtPred32 F (t * b) := by
    unfold IsMatrixLePred10 IsMatrixLtPred32
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  have hc1 : c ∈ (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).1 := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_left hc
  have hc0 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_right hc)
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at hc0
  have h_step_hyp_34514 : arithmeticAction (A.pl ℓ).T.W (IsMatrixLePred10 F (t * b)) c = c := by
    rw [h_step_hyp_60428, matrix_eq_lem_788, core_arithmetic_eq_lem_248, hc0, sub_zero]
  unfold WittSubspaceNs1028.IsPolyPadicValPrimeExistsPred
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  intro v
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  set i := 2 * F.MatrixLinearNs1918 - t * b with hi
  set d := arithmeticAction (A.pl ℓ).T.W (mvpolyPolyDef_248 F (t * b) i v) c with h_abs_hyp_130
  have prop_fld_1984 : (F.wittSubspaceDef_330 b B).map (matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ fun r : Fin (2 * F.MatrixLinearNs1918) => (r, v))) ≤ F.AbsAbsVariant b B v := by
    rw [matrix_linear_eq_lem_5248, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.1 hx
    exact (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hz) v
  have hd : d ∈ (A.IsPolynomialRingsExistsPred102 ℓ ((F.AbsAbsVariant b B v).tensorLiouvilleDef_10 (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918)))).1 := by
    have e1 := A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ (matrixCoeffDef_6 ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.MatrixLinearNs1918)) ⊤ (F.AbsAbsVariant b B v)
    rw [top_inf_eq, poly_eq_lem_246] at e1
    rw [h_integrable_hyp_56, e1, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map (mvpolyPolyDef_248 F (t * b) i v)).1 := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨c, hc1, rfl⟩
      exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 ((A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone le_top)) h1
    · apply CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2
      rw [h_abs_hyp_130, ← core_arithmetic_eq_lem_24950, poly_eq_lem_338 F hmi v, core_arithmetic_eq_lem_24950, h_step_hyp_34514]
      have h2 : arithmeticAction (A.pl ℓ).T.W (IsCoreArithmeticExistsPred526 ℤ fun r : Fin (2 * F.MatrixLinearNs1918) => (r, v)) c ∈
          ((A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map (IsCoreArithmeticExistsPred526 ℤ fun r : Fin (2 * F.MatrixLinearNs1918) => (r, v))).1 :=
        CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨c, hc1, rfl⟩
      exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 ((A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone prop_fld_1984)) h2
  refine ⟨arithmeticAction (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : arithmeticAction (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.IsPolynomialRingsExistsPred102 ℓ ((F.AbsAbsVariant b B v).tensorLiouvilleDef_10
        (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918)))).map (trunc ℤ b i)).1 :=
      CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨d, hd, rfl⟩
    have h4 := A.convex_measure_eq_of_matrix_lem_88 ℓ (trunc ℤ b i)
      ((F.AbsAbsVariant b B v).tensorLiouvilleDef_10 (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918)))
    rw [matrix_lt_lem_122, WittSubspaceNs1028.poly_eq_lem_12 F hb h_step_hyp_29220 hB hfin v h_step_hyp_24042] at h4
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h4 h3
  · rw [h_abs_hyp_130, ← core_arithmetic_eq_lem_24950, ← core_arithmetic_eq_lem_24950, Matrix.mul_assoc, poly_matrix_eq_lem F b hmi v]
    funext j
    simp only [matrix_sum_iff_lem_12, Matrix.of_apply]

end ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1790
