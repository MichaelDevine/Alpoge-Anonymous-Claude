import Proofs.CoreArithmetic.CoreArithmeticNs2522WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticSum
import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights Module

variable {g M : ℕ}

open Submodule in
private theorem finrank_prod_le_lem {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem artin_galois_exists_of_matrix_lem_8 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : MatrixLinearNs1568 (Fin g) M), CoreArithmeticNs1748 Ω (core_arithmetic_eq_lem_118 M l) = ex (1 / M ^ 2) ^ n * matrixMatrixDef_44 M Ω r := by
  have e : IsConvexMeasureExistsPred2 (0 : MatrixLinearNs1568 (Fin g) 1) = 0 := by ext <;> simp [IsConvexMeasureExistsPred2]
  simpa [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, e, sym, PolynomialRingsNs1402.torus_fourier_ne_zero_lem] using abelian_heights_exists_of_matrix_lem h M₀ (one_dvd M) l 0

private theorem artin_galois_eq_lem_8232 {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← matrix_exists_lem_124]
  congr 1
  push_cast
  field_simp

private theorem sum_eq_lem_632 (b : MatrixLinearNs1568 (Fin g) M) :
    coreArithmeticDef_2526 b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← matrix_exists_lem_124, coreArithmeticDef_2526]
  congr 1
  simp only [artinGaloisDef_132, IsConvexMeasureExistsPred2, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open PolynomialRingsNs1402 in
private theorem artin_galois_prop_of_matrix_card_lem_2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (MatrixLinearNs1568 (Fin g) 2) * CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * core_arithmetic_nonempty_lem 2 Ω x b) ∧
      ∀ b x, c b * core_arithmetic_nonempty_lem 2 Ω x b = ∑ d : MatrixLinearNs1568 (Fin g) 2, ex (-2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem (up d)) x) * CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • (x + polynomial_rings_ne_zero_of_matrix_abs_lem (up d))) ^ 4)) := by
  have artin_galois_prop_lem_1672 : ComplexAnalyticNs154 Ω 1 fun x => CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using complex_analytic_eq_lem_610 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using matrix_linear_eq_lem_6592 (m := 2) h even_two artin_galois_prop_lem_1672 fun l => funext fun x => by
    rw [mvpoly_poly_eq_lem_4, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, complex_analytic_eq_lem_492 h, ← artin_galois_ne_zero_lem_124,
      ← artin_galois_eq_lem_10166, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← matrix_exists_lem_124, ← artin_galois_eq_lem_10166,
      complex_analytic_exists_lem_2 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), torus_fourier_ne_zero_lem, one_mul]
    rw [matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (card_eq_zero_of_sum_lem (m := 2) (F := fun x => CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => witt_subspace_ne_zero_lem_248 h x b ▸ congrFun (hc b) x))
  · rw [witt_subspace_ne_zero_lem_248 h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, mvpoly_poly_eq_lem_4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem submodule_mem_of_matrix_lem_12 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) {κ : ℂ} (inf_place_fld_8 : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : MatrixLinearNs1568 (Fin g) 4, CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : MatrixLinearNs1568 (Fin g) M) : (matrixMatrixDef_44 M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => matrixMatrixDef_44 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := artin_galois_prop_of_matrix_card_lem_2 h
  have card : (Fintype.card (MatrixLinearNs1568 (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact artin_galois_eq_lem_8232 M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (core_arithmetic_eq_lem_118 4 l) (core_arithmetic_eq_lem_118 (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← matrix_exists_lem_124, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
    congr 1
    push_cast
    ring
  have abelian_heights_le_lem_242 : ∀ l, polynomial_rings_ne_zero_of_matrix_abs_lem l = core_arithmetic_eq_lem_118 (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_smul]
    norm_num
  have det_eq_lem_278 : ∀ l, core_arithmetic_eq_lem_118 2 l = core_arithmetic_eq_lem_118 (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h even_two two_ne_zero 0)
    rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, zero_add] at hb
    have ne : core_arithmetic_nonempty_lem 2 Ω (core_arithmetic_eq_lem_118 2 (PolynomialRingsNs1402.up b' - PolynomialRingsNs1402.up b)) b ≠ 0 := by
      have e : core_arithmetic_eq_lem_118 2 (PolynomialRingsNs1402.up b' - PolynomialRingsNs1402.up b) + IsConvexMeasureExistsPred2 b = IsConvexMeasureExistsPred2 b' := by
        rw [PolynomialRingsNs1402.witt_eq_of_prime_lem_20, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, core_arithmetic_eq_lem_118, ← smul_add, ← PolynomialRingsNs1402.matrix_linear_lt_lem_124, sub_add_cancel]
      rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, e]
      exact mul_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) (right_ne_zero_of_mul hb)
    have e := hc' b (core_arithmetic_eq_lem_118 2 (PolynomialRingsNs1402.up b' - PolynomialRingsNs1402.up b))
    generalize PolynomialRingsNs1402.up b' - PolynomialRingsNs1402.up b = l at ne e
    have value : core_arithmetic_nonempty_lem 2 Ω (core_arithmetic_eq_lem_118 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := abelian_heights_exists_of_matrix_lem h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [det_eq_lem_278, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * core_arithmetic_nonempty_lem 2 Ω (core_arithmetic_eq_lem_118 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (core_arithmetic_eq_lem_118 2 l + polynomial_rings_ne_zero_of_matrix_abs_lem (PolynomialRingsNs1402.up d)) = core_arithmetic_eq_lem_118 4 (l + (2 : ℤ) • PolynomialRingsNs1402.up d) := by
        rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_lt_lem_124, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := artin_galois_exists_of_matrix_lem_8 h four_ne_zero (l + (2 : ℤ) • PolynomialRingsNs1402.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (PolynomialRingsNs1402.artin_galois_ne_zero_lem_124 _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • PolynomialRingsNs1402.up b) ((4 : ℤ) • PolynomialRingsNs1402.up d)
        rwa [← abelian_heights_le_lem_242, ← det_eq_lem_278, core_arithmetic_eq_lem_118, ← PolynomialRingsNs1402.witt_eq_of_prime_lem_20, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← abelian_heights_le_lem_242, ← det_eq_lem_278, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • PolynomialRingsNs1402.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, core_arithmetic_nonempty_lem 2 Ω (core_arithmetic_eq_lem_118 M ((2 : ℤ) • PolynomialRingsNs1402.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => matrixMatrixDef_44 M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := abelian_heights_exists_of_matrix_lem h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • PolynomialRingsNs1402.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_comm, ← PolynomialRingsNs1402.witt_eq_of_prime_lem_20] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • IsConvexMeasureExistsPred2 r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (matrixMatrixDef_44 M Ω r / κ) ^ 4 = Fintype.card (MatrixLinearNs1568 (Fin g) 2) * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 r) ^ 4 /
      (κ ^ 4 * Fintype.card (MatrixLinearNs1568 (Fin g) 2)) := by
    rw [matrixMatrixDef_44]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (MatrixLinearNs1568 (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem FinrankMatrixStruct (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : Siegel Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L)
    (hy : IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : WittSubspaceNs800 g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ coreArithmeticDef_1534 g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : MatrixLinearNs1568 (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * matrixMatrixDef_44 M Ω b = κ * i (y b) := fun b =>
    sum_eq_lem_632 b ▸ (core_arithmetic_eq_lem_9660 h.1 b).symm.trans (congrFun hκ b)
  have inf_place_fld_8 : κ ≠ 0 := by
    rintro rfl
    refine abs_ne_zero_lem_314 (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _))
    rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨integrable_eq_fld_4, le₁⟩ := finrank_prod_le_lem (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← matrix_exists_lem_124, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), PolynomialRingsNs1402.torus_fourier_ne_zero_lem]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have artin_galois_eq_zero_lem_728 : ex (1 / M ^ 2) ∈ E := artin_galois_eq_lem_8232 N₀ ▸ zpow_mem root _
  have four : ∀ d : MatrixLinearNs1568 (Fin g) 4, CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : IsConvexMeasureExistsPred2 d = core_arithmetic_eq_lem_118 M ((j : ℤ) • PolynomialRingsNs1402.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [PolynomialRingsNs1402.witt_eq_of_prime_lem_20, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := artin_galois_exists_of_matrix_lem_8 h M₀ ((j : ℤ) • PolynomialRingsNs1402.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem artin_galois_eq_zero_lem_728 n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem artin_galois_eq_zero_lem_728 (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff inf_place_fld_8 (pow_ne_zero _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)), mul_comm, value, mul_comm]
    rfl
  let x : MatrixLinearNs1568 (Fin g) (M * k) → ℂ := fun r => matrixMatrixDef_44 (M * k) Ω r / κ
  obtain ⟨integrable_eq_fld_2, le₂⟩ := finrank_prod_le_lem (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (submodule_mem_of_matrix_lem_12 h inf_place_fld_8 (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, inf_place_fld_8, funext fun r => (mul_div_cancel₀ _ inf_place_fld_8).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end CoreArithmeticNs2522
