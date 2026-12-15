import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic1578
import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical NNReal

theorem matrix_linear_eq_lem_366 : IsMatrixLinearEqPred476 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr co matrix_linear_iff_lem_120 rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨matrix_linear_mem_lem_1776, -, -, -, -, sum_ne_zero_of_abs_lem⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.convexMeasureDef_14 := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have norm_sum_eq_lem_28 : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.val_le_lem_110 X n i q ≤ 1) → ∀ i, _ := fun j q hq core_arithmetic_eq_lem_15176 =>
    sum_ne_zero_of_abs_lem n q (core_arithmetic_eq_lem_15176 _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (artin_galois_iff_lem_136 cl).1 hq y
  have g2 : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
  have mvpoly_poly_le_of_submodule_lem := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).deg_ne_lem := fun i => by
      rw [core_arithmetic_eq_lem_3516, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    matrix_linear_eq_lem_78 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [SchemesCurvesNs8.deg_ne_lem] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.val_le_lem_110 X n i q ≤ 1) ∧
      coeff_eq_lem_6 X n (cen M x) x (matrix_linear_eq_lem_8260 j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := mvpoly_poly_le_of_submodule_lem j (by omega)
    obtain ⟨d1, on⟩ := mvpoly_poly_le_of_submodule_lem (j + 1) (by omega)
    simp only [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.CoreArithmeticStepNs2 n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < genus Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.CoreArithmeticStepNs2 n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.CoreArithmeticStepNs2 n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, core_arithmetic_eq_lem_15176, rfl⟩ := on y hy
    have c1 := (norm_sum_eq_lem_28 _ q hq core_arithmetic_eq_lem_15176 (matrix_linear_eq_lem_8260 j)).schemes_curves_eq_of_matrix_lem fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((artin_galois_le_lem_818.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => core_arithmetic_eq_zero_lem_360 M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (artin_galois_iff_lem_136 cl).2 fun P => ?_, s2⟩
      have witt_subspace_eq_lem_2272 := (artin_galois_iff_lem_136 cl).1 (s1 i) P
      rw [Finsupp.add_apply, core_arithmetic_eq_lem_24638, core_arithmetic_eq_lem_2342 _ ⟨i, P⟩] at witt_subspace_eq_lem_2272 ⊢
      split_ifs at witt_subspace_eq_lem_2272 ⊢ with e
      · have matrix_linear_ne_zero_lem_38 := (hM.par (M.sp x)).2.1
        rw [e] at matrix_linear_ne_zero_lem_38 h0 hx
        rw [Finsupp.smul_apply, (artin_galois_le_lem_818.skel L S).2.1, if_neg hx, smul_zero, zero_add, core_arithmetic_iff_lem_658 _ co matrix_linear_ne_zero_lem_38] at witt_subspace_eq_lem_2272 ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ matrix_linear_eq_lem_8260 j by rw [matrix_linear_eq_lem_8260]; omega)).elim (witt_subspace_eq_lem_2272 l) fun h => h ▸ h0
      · exact witt_subspace_eq_lem_2272)
    refine ⟨(coeff_eq_lem_6 X n (cen M x) x (matrix_linear_eq_lem_8260 j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [core_arithmetic_le_lem_1430 hM, c1] using core_arithmetic_eq_lem_15176 i
    · rw [← core_arithmetic_iff_lem_474 X co matrix_linear_mem_lem_1776 n _ (_ • q), map_smul, core_arithmetic_iff_lem_474, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.val_le_lem_110 X n i q ≤ 1) ∧
      ∀ i, coeff_eq_lem_6 X n (cen M x) x (matrix_linear_eq_lem_8260 i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 matrix_linear_eq_lem_9940 using ih
    obtain ⟨q, hq, core_arithmetic_eq_lem_15176, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, coeff_eq_lem_6 X n (cen M x) x (matrix_linear_eq_lem_8260 l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (core_arithmetic_le_lem_4722 X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (core_arithmetic_le_lem_6352 hM (core_arithmetic_eq_lem_15176 i) (sum_le_lem_716 hM _ fun l hl =>
        core_arithmetic_le_lem_5266 hM (norm_sum_eq_lem_28 _ q hq core_arithmetic_eq_lem_15176 _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← core_arithmetic_iff_lem_474 X co matrix_linear_mem_lem_1776, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, core_arithmetic_iff_lem_474, matrix_linear_eq_lem_9940 l (by simpa using hl)], core_arithmetic_iff_lem_474]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (core_arithmetic_iff_lem_658 X co matrix_linear_mem_lem_1776 n _ q).1 ((artin_galois_iff_lem_136 cl).1 hq x) _ (by rw [Finsupp.single_eq_same, matrix_linear_eq_lem_8260]; omega)
  choose e e1 e2 matrix_linear_eq_lem_9940 using ex
  refine ⟨e, fun j => ⟨e1 j, matrix_linear_eq_lem_9940 j⟩, e2, fun j => ⟨?_, fun i => (norm_sum_eq_lem_28 _ _ (e1 j) (e2 j) _).convex_measure_mem_lem_14 ?_⟩⟩
  · rw [← core_arithmetic_eq_lem_24638]
    exact ((polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [matrix_linear_eq_lem_9940]
    split_ifs <;> simp [MatrixLinearExpansionNs]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
