import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3368
open Matrix Complex Finset PureShimura.L
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 rho ArtinGaloisStruct496 CoreArithmeticNs938)
open CombinatoricsGraphNs1064 (tensorKronecker)
open NormedSpace (exp)

theorem core_arithmetic_iff_lem_766 (D : PolynomialRingsNs280) : ∀ x ∈ D.X, ∀ v, (400 : ℕ) * derivDef_10 D x v ≤ 1 → ∃ x' ∈ D.X, derivDef_10 D x x' ≤ (400 : ℕ) * derivDef_10 D x v ∧
    (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0 := fun x hx v core_arithmetic_eq_lem_15176 => (by
  have h := matrix_linear_mem_lem_2604 hx
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  have e : ∀ v, derivDef_10 D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have val_fld_3528 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := core_arithmetic_le_lem_4928 (by rw [e] at core_arithmetic_eq_lem_15176; push_cast at core_arithmetic_eq_lem_15176; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := core_arithmetic_le_lem_6802 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ matrixMatrixDef_250 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [ideal_eq_lem_78, matrix_eq_lem_2460, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, core_arithmetic_le_lem_1694⟩, mvpolyPolySumDef_62⟩ := (matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)})
    ((closed_eq_lem_2 D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := matrix_linear_mem_lem_2604 hy
  have y2 := H y hy core_arithmetic_le_lem_1694
  have h_val_hyp_172 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) = 0 := MatrixLinearNs126.matrix_linear_le_lem_170 (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← matrix_linear_eq_zero_lem_1314]
      refine (congrArg (fun z => -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => mvpolyPolySumDef_62 ⟨cont_mem_lem_18 _ hy, o⟩) core_arithmetic_le_lem_1694.trans
    rwa [mul_one, mul_zero, add_zero, matrix_eq_lem_1910, neg_dotProduct, neg_neg, matrix_eq_lem_1636, neg_eq_zero, dotProduct_comm] at this)
  have IsWittSubspaceLtPred50 : ad D.L ℝ v *ᵥ y = 0 := by rw [matrix_eq_lem_1910, h_val_hyp_172, neg_zero]
  obtain ⟨N', m'⟩ := core_arithmetic_exists_lem_162 h'
  have h_eventually_hyp_96 : N' (y - v) ≤ 1 / 2 := core_arithmetic_le_lem_4928 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.val_mem_lem y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_eq_hyp_5448 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.matrix_linear_le_of_matrix_lem_2 (y - v) (ad D.L ℝ y *ᵥ w)
    rw [matrix_linear_eq_lem_7996, sub_mulVec, matrix_linear_eq_lem_128 v, IsWittSubspaceLtPred50, z, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero, sub_zero, matrix_eq_lem_1910, map_neg_eq_map,
      (m'.pp _ (matrix_linear_eq_lem_5566 h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ IsWittSubspaceLtPred50⟩, h_eq_hyp_5448⟩
  obtain ⟨b, k, rfl⟩ := core_arithmetic_exists_lem_338 hz hy
  have t : matrixDef_210 D.L y *ᵥ (absDef_232 D.L y b - y) = absDef_232 D.L y b - y := by
    rw [mulVec_sub, matrix_eq_lem_2460, matrixDef_210, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_eq_hyp_5448 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (matrixDef_210 D.L y *ᵥ ·) (core_arithmetic_eq_lem_20642 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (matrix_linear_eq_lem_8440 h'.1).matrix_linear_le_of_matrix_lem_2, t, show matrixDef_210 D.L y *ᵥ b = -b from k.1, matrix_eq_lem_2460, matrix_linear_eq_lem_11984,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • core_arithmetic_eq_lem_20642 k)
end PureShimura.CoreArithmeticNs3368
