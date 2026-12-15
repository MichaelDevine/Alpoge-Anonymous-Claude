module

public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs838
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem matrix_log_card_exists_lem (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : matrixLogPrimeDef (fromRows g g') = matrixLogPrimeDef g + matrixLogPrimeDef g' :=
  Fintype.sum_sum_type _

theorem log_card_le_of_matrix_lem_4 {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    matrixLogPrimeDef g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [matrixLogPrimeDef, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem log_abs_le_lem_70 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ coreArithmeticDef_2634 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [coreArithmeticDef_2634]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem log_abs_le_lem_14 (m : ℕ) : m * Real.log 2 ≤ coreArithmeticDef_2634 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [coreArithmeticDef_2634]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact log_abs_le_lem_70 two_pos     (by linarith)

theorem log_le_of_matrix_lem_4 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (matrixMatrixDef_2 g) ≤ Real.log q := by
  rcases (matrixMatrixDef_2 g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {S S' : A.M.Sub ι}

theorem log_le_of_matrix_lem [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.convex_measure_eq_lem_7024 S g ≤ ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q + matrixLogPrimeDef g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • matrixMatrixDef_262 ℚ s) * matrixMatrixDef_262 ℚ g = 1 := by
    rw [Matrix.smul_mul, ← core_arithmetic_eq_of_matrix_lem, hs, matrix_eq_lem_968, matrix_lt_lem_2, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.IsAbsExistsPred156 g S hS inj
  have := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_4 hq) (ConvexMeasureNs826.matrix_le_lem_220 S)
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, card_eq_lem_12, core_arithmetic_eq_of_matrix_lem_10 hs', inf_bot_eq, matrix_linear_eq_zero_lem_1686]
  linarith

theorem log_card_le_lem_298 {X : A.M.Sub (ι ⊕ κ)} (hX : A.ConvexMeasureNs104 X) :
    d.convex_measure_eq_lem_7024 X (matrixDef_212 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, core_arithmetic_eq_lem_10514, d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_6724 (matrix_eq_lem_860 _ hX), matrix_linear_eq_zero_lem_1686]
  linarith

theorem log_abs_eq_lem_28 (hS : A.ConvexMeasureNs104 S) {q : ℤ} (hq : q ≠ 0) :
    d.convex_measure_eq_lem_7024 S (q • matrixDef_774 κ ι) = ConvexMeasureNs826.matrixLinearDef_900 S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * matrixDef_774 κ ι = 1 := by
    ext i j
    simp [mul_apply, matrixDef_774, one_apply]
  rw [witt_subspace_eq_lem_2598 d hS hq, convex_measure_eq_of_matrix_lem_136 d split, matrix_eq_lem_204, d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_6724 hS, matrix_linear_eq_zero_lem_1686, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  ring

theorem log_card_le_of_matrix_lem_8 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.convex_measure_eq_lem_7024 S t ≤ ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log q + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : matrixDef_212 κ ι * g = t := by
    ext k i
    simp [g, mul_apply, matrixDef_212]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have h_le_hyp_4404 : card_eq_lem_12 t S ≤ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ g - matrixMatrixDef_262 ℚ ((q : ℤ) • matrixDef_774 κ ι)) ⊥ := fun x hx => by
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_788, sub_eq_zero, matrix_linear_eq_of_matrix_lem_838, matrix_eq_lem_2080, submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx.2),
      matrix_eq_lem_968, matrix_eq_lem_968, convex_measure_eq_lem_5700, convex_measure_eq_lem_5700, matrix_lt_lem_2, core_arithmetic_eq_lem_248, abs_lt_lem_460]
    ext (k | i) <;> simp
  have hmul := witt_subspace_eq_of_matrix_lem_110 d hS (matrixDef_212 κ ι) g
  rw [proj, convex_measure_eq_of_matrix_lem_130 d h_le_hyp_4404, log_abs_eq_lem_28 d (convex_measure_eq_of_matrix_lem_150 t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have h_step_hyp_6472 := log_le_of_matrix_lem d hS hq' left norm
  have h_eq_hyp_4572 := log_card_le_lem_298 d (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ g) hS)
  have hrows := log_card_le_of_matrix_lem_4 (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := log_abs_le_lem_70 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := log_abs_le_lem_14 (Fintype.card (κ ⊕ ι))
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S, add_mul] at h_step_hyp_6472
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem matrix_card_le_lem_2 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.deg S + d.deg S' + A.tau_2 (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := convex_measure_eq_lem_7706 hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : matrixDef_212 ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, matrixDef_212]
  have cast : matrixMatrixDef_262 ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have h_step_hyp_49114 : core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 g (matrix_linear_prop_lem_1388 S S')) = S ⊔ S' := by
    rw [core_arithmetic_eq_lem_20108, ← IsAbsExistsPred156, ← witt_subspace_eq_of_matrix_lem_54, proj, IsAbsExistsPred156, matrix_linear_eq_of_matrix_lem_660, matrix_lt_lem_2, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : flat (IsAbsExistsPred156 g (matrix_linear_prop_lem_1388 S S')) = S ⊓ S' := submodule_iff_lem_212 fun y => by
    simp only [matrix_linear_iff_of_matrix_lem, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, abs_lt_lem_460, cast, matrix_eq_lem_1444, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : matrixLogPrimeDef g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (matrix_log_card_exists_lem (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (log_card_le_of_matrix_lem_4 fun k => ?_)
      (log_card_le_of_matrix_lem_4 fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have h_eq_hyp_2368 := witt_subspace_eq_of_matrix_lem_78 d hX (matrixDef_212 ι ι) g
  rw [proj, prime_eq_zero_of_matrix_lem split, prime_eq_zero_of_matrix_lem split] at h_eq_hyp_2368
  have h_step_hyp_6472 := log_le_of_matrix_lem d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [convex_measure_eq_of_matrix_lem_136 d split, d.convex_measure_eq_lem_4092 _ _ hS hS', Nat.cast_one, Real.log_one] at h_step_hyp_6472
  have h_eq_hyp_4572 := d.cut _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ g) hX)
  rw [h_step_hyp_49114, matrix_linear_exists_of_mvpoly_poly_lem_80, Fintype.card_sum] at h_eq_hyp_4572
  have log_le_lem_474 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have artin_galois_exists_of_prod_lem_2 := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at h_eq_hyp_4572
  nlinarith

end CombinatoricsGraphNs838
end PlacedTensorLiouville
