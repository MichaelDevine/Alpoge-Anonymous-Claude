module
public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs838
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem matrix_log_card_exists_lem (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    matrixLogPrimeDef (fromRows g g') = matrixLogPrimeDef g + matrixLogPrimeDef g' := by
  rw [matrixLogPrimeDef, Fintype.sum_sum_type]
  rfl

theorem log_card_le_of_matrix_lem_4 {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    matrixLogPrimeDef g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold matrixLogPrimeDef
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem log_abs_le_lem_70 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ coreArithmeticDef_2634 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [coreArithmeticDef_2634]
  · unfold coreArithmeticDef_2634
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem log_abs_le_lem_14 (m : ℕ) : m * Real.log 2 ≤ coreArithmeticDef_2634 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [coreArithmeticDef_2634]
  · exact log_abs_le_lem_70 two_pos (by norm_cast; omega)

theorem log_le_of_matrix_lem_4 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (matrixMatrixDef_2 g) ≤ Real.log q := by
  rcases (matrixMatrixDef_2 g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {S S' : A.M.Sub ι}

theorem log_le_of_matrix_lem [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.convex_measure_eq_lem_7024 S g ≤ ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q + matrixLogPrimeDef g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have det_exists_lem_30 : card_eq_lem_12 g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← matrix_linear_eq_of_matrix_lem_934 s g S, hs, mvpoly_poly_le_lem hc' (t := 1) (by rw [CombinatoricsGraphNs838.matrix_eq_lem_968, CombinatoricsGraphNs838.matrix_lt_lem_2]) S,
      CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq]
    exact bot_inf_eq _
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [det_exists_lem_30, matrix_linear_eq_zero_lem_1686]
  linarith [d.IsAbsExistsPred156 g S hS hinj, mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_4 hq) (ConvexMeasureNs826.matrix_le_lem_220 S)]

theorem log_card_le_lem_298 {X : A.M.Sub (ι ⊕ κ)} (hX : A.ConvexMeasureNs104 X) :
    d.convex_measure_eq_lem_7024 X (matrixDef_212 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [core_arithmetic_eq_lem_10514, d.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot ι) (matrix_eq_lem_860 _ hX), matrix_linear_eq_zero_lem_1686, zero_add]
  linarith [d.cut X hX]

theorem log_abs_eq_lem_28 (hS : A.ConvexMeasureNs104 S) {q : ℤ} (hq : q ≠ 0) :
    d.convex_measure_eq_lem_7024 S (q • matrixDef_774 κ ι) = ConvexMeasureNs826.matrixLinearDef_900 S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (matrixDef_774 κ ι)ᵀ * matrixDef_774 κ ι = 1 := by
    ext i j
    simp [matrixDef_774, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [witt_subspace_eq_lem_2598 d hS hq, convex_measure_eq_of_matrix_lem_136 d hsplit, matrix_eq_lem_204, d.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot κ) hS, matrix_linear_eq_zero_lem_1686]
  simp [matrix_linear_prop_lem_1388, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem log_card_le_of_matrix_lem_8 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.convex_measure_eq_lem_7024 S t ≤ ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log q + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := witt_subspace_eq_of_matrix_lem_110 d hS (matrixDef_212 κ ι) g
  rw [show matrixDef_212 κ ι * g = t by ext k i; simp [g, matrixDef_212, Matrix.mul_apply]] at hmul
  have det_exists_lem_30 : d.convex_measure_eq_lem_7024 (card_eq_lem_12 t S) g = ConvexMeasureNs826.matrixLinearDef_900 (card_eq_lem_12 t S) * Real.log q := by
    rw [convex_measure_eq_of_matrix_lem_130 d (t' := (q : ℤ) • matrixDef_774 κ ι), log_abs_eq_lem_28 d (convex_measure_eq_of_matrix_lem_150 t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.1 hx).2)
      refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, matrix_sum_iff_lem_12, matrixDef_774, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S)
  have hrows := log_card_le_of_matrix_lem_4 (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have matrix_linear_eq_lem_4296 := log_card_le_lem_298 d (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows matrix_linear_eq_lem_4296
  linarith [log_le_of_matrix_lem d hS hq' hs hg, log_abs_le_lem_14 (Fintype.card ι + Fintype.card κ),
    log_abs_le_lem_70 (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem matrix_card_le_lem_2 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.deg S + d.deg S' + A.tau_2 (fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.ConvexMeasureNs104 (matrix_linear_prop_lem_1388 S S') := CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have artin_galois_eq_lem_9628 : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, artin_galois_eq_lem_9628] using congrArg (s *ᵥ ·) h
  have hpu : matrixDef_212 ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, matrixDef_212, Matrix.mul_apply]
  have h_step_hyp_6472 := d.IsAbsExistsPred156 u _ hX hinj
  rw [prime_eq_zero_of_matrix_lem artin_galois_eq_lem_9628, d.convex_measure_eq_lem_4092 _ _ hS hS'] at h_step_hyp_6472
  have hsup := mul_le_mul_of_nonneg_left (log_le_of_matrix_lem_4 (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (ConvexMeasureNs826.matrix_le_lem_220 (matrix_linear_prop_lem_1388 S S'))
  have hrows := log_card_le_of_matrix_lem_4 (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have h_eq_hyp_4572 := d.cut _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ u) hX)
  have h_eq_hyp_2368 := witt_subspace_eq_of_matrix_lem_78 d hX (matrixDef_212 ι ι) u
  rw [hpu, prime_eq_zero_of_matrix_lem artin_galois_eq_lem_9628, prime_eq_zero_of_matrix_lem artin_galois_eq_lem_9628, add_zero, add_zero] at h_eq_hyp_2368
  have h_step_hyp_49114 : core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 u (matrix_linear_prop_lem_1388 S S')) = S ⊔ S' := by
    unfold core_arithmetic_eq_lem_20108 IsAbsExistsPred156 matrix_linear_prop_lem_1388
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, hpu, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_660, CombinatoricsGraphNs838.matrix_lt_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_624,
      CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
  have hact : ∀ x, arithmeticAction A.M.W (matrixMatrixDef_262 ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, matrix_sum_iff_lem_12, Fintype.sum_sum_type, Matrix.one_apply]
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : flat (IsAbsExistsPred156 u (matrix_linear_prop_lem_1388 S S')) = S ⊓ S' := by
    refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ?_
    simp only [flat, IsAbsExistsPred156, matrix_linear_prop_lem_1388, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678,
      abs_lt_lem_460, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, h_step_hyp_49114, matrix_linear_exists_of_mvpoly_poly_lem_80] at hrows h_eq_hyp_4572 hsup
  have core_arithmetic_eq_lem_23628 : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end CombinatoricsGraphNs838
end PlacedTensorLiouville
