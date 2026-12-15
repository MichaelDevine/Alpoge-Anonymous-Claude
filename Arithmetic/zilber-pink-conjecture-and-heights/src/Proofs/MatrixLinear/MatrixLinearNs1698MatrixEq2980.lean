import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878
import Proofs.MatrixLinear.MatrixLinearNs748FinrankSubmoduleLe

set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix MatrixLinearNs2372

theorem matrix_eq_lem_2980 {κ n : Type} [Fintype κ] [Fintype n] [DecidableEq n] (C : Matrix κ n ℝ) :
    ∃ Z : Matrix n n ℝ, C * (Z * (Cᵀ * C)) = C := by
  obtain ⟨z, hz⟩ := (toLin' (Cᵀ * C)).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨z', hz'⟩ := z.exists_extend
  refine ⟨LinearMap.toMatrix' z', ext_iff_mulVec.2 fun x => ?_⟩
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_sub, ← conjTranspose_mul_self_mulVec_eq_zero,
    conjTranspose_eq_transpose_of_trivial, mulVec_sub, sub_eq_zero, ← mulVec_mulVec x, LinearMap.toMatrix'_mulVec]
  exact (congrArg (toLin' (Cᵀ * C)) (LinearMap.congr_fun hz' ⟨_, x, rfl⟩)).trans
    (congrArg Subtype.val (LinearMap.congr_fun hz ⟨_, x, rfl⟩))

theorem matrix_linear_prop_of_sum_lem_102 {K n : Type} [CommRing K] [Fintype n] {r : ℕ} (β : n → MatrixLinearNs1734 r ℤ) (q : ℤ) (z : n × n → ℤ) (i j : Fin r) (s : MatrixLinearNs1734 r K)
    (hs : s.IsSymm) : ((q • (single i j 1 + single j i 1) - ∑ p : n × n, (2 * z p * β p.1 i j) • β p.2 : MatrixLinearNs1734 r ℤ).map
      (Int.cast : ℤ → K) * s).trace = 2 * q * s i j - ∑ p : n × n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) *
        β p.1 i j := by
  let f : MatrixLinearNs1734 r ℤ →+ K := AddMonoidHom.mk' (fun A => (A.map (Int.cast : ℤ → K) * s).trace) fun A B => by
    rw [Matrix.map_add _ Int.cast_add, Matrix.add_mul, trace_add]
  have h : ∀ i j, f (single i j 1) = s j i := fun i j => by
    show ((single i j (1 : ℤ)).map (Int.castRingHom K) * s).trace = _
    rw [map_single, trace_single_mul, map_one, one_smul]
  show f _ = _ - ∑ p : n × n, (2 * z p * f (β p.2)) * β p.1 i j
  simp only [map_sub, map_sum, map_zsmul, map_add, h, hs.apply i j]
  simp only [zsmul_eq_mul]
  push_cast
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => by ring

theorem core_arithmetic_eq_lem_16146 (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) : IsAbsExistsPred112 := fun r => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (MatrixLinearNs1734 r ℚ) = n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := matrix_linear_eq_lem_11546 (Fin n × Fin n)
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ MatrixLinearNs748.finrank_submodule_le_lem_16 {A ∈ L | ∃ B : MatrixLinearNs1734 r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have core_arithmetic_eq_lem_23628 : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (core_arithmetic_eq_lem_23628 k).apply]
  have coreArithmeticDef_2492 : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have sumDef_200 : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, witt_subspace_eq_lem_336, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (coreArithmeticDef_2492 (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          coreArithmeticDef_2492 (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_2980 (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ IsConvexMeasureExistsPred82 a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have matrix_linear_eq_lem_4104 : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have mvpoly_poly_eq_lem_1986 : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (matrix_linear_eq_lem_4104 _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have polynomial_rings_eq_lem_4406 : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (matrix_linear_eq_lem_4104 _) (Nat.mul_le_mul_right _ mvpoly_poly_eq_lem_1986)
  have matrix_linear_mem_lem_1776 : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast matrix_linear_mem_lem_1776 p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at witt_subspace_eq_lem_336 matrix_linear_mem_lem_1776 polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 : q ≤ W * (Y + 2) ^ 2 := witt_subspace_eq_lem_336.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) polynomial_rings_eq_lem_3516).trans polynomial_rings_eq_lem_4406, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (core_arithmetic_eq_lem_23628 _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (core_arithmetic_eq_lem_23628 l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast polynomial_rings_eq_lem_4406 : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (coreArithmeticDef_2492 (by rw [Nat.abs_cast]; exact_mod_cast polynomial_rings_eq_lem_3516) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        coreArithmeticDef_2492 (coreArithmeticDef_2492 (coreArithmeticDef_2492 abs_two.le (matrix_linear_mem_lem_1776 p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, matrix_linear_prop_of_sum_lem_102 β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (matrix_linear_ne_zero_lem_38 ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, matrix_linear_prop_of_sum_lem_102 β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)

theorem matrix_linear_eq_lem_7758 : IsMatrixLinearEqPred1046 := fun x => core_arithmetic_eq_lem_16146 x.matrix_linear_eq_lem_11546

end OptimalSubvarieties.MatrixLinearNs1698
