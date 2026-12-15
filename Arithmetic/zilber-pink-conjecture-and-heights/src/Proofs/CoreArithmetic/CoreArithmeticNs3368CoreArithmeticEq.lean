import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3368
open Matrix Complex Finset PureShimura.L
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 rho ArtinGaloisStruct496 CoreArithmeticNs938 MatrixLinearNs1174)
open CombinatoricsGraphNs1064 (tensorKronecker)
open NormedSpace (exp)
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y b : IsPolynomialRingsEqPred490 n ℝ} {N : Seminorm ℝ (IsPolynomialRingsEqPred490 n ℝ)}
end
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem core_arithmetic_eq_lem_14776 (combinatoricsGraphDef_234 : ArtinGaloisStruct496) : MatrixLinearNs1174 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := core_arithmetic_le_lem_6802 hx hy (c := 8 * n + 4) (by omega)
  have h := matrix_linear_mem_lem_2604 hy
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  obtain ⟨N', m'⟩ := core_arithmetic_exists_lem_162 (matrix_linear_mem_lem_2604 hx)
  have e : ∀ v, euclid_norm_eq_lem_8 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, euclid_norm_eq_lem_8 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.val_mem_lem x v).trans ?_, fun T p MatrixLinearNs2180 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [derivDef_10, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((combinatoricsGraphDef_234 D y hy).2.2.1 x hx).2.2.1, derivDef_10, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t MatrixLinearNs2180, mul_nonneg n0 MatrixLinearNs2180]
  · obtain ⟨b, k, rfl⟩ := core_arithmetic_exists_lem_338 hx hy
    obtain ⟨A, B⟩ := m.IsMvpolyPolyCardExistsPred10 h k
    rw [matrix_linear_eq_lem_3852 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), derivDef_10, e]
    refine (m.IsMvpolyPolyMvpolyLePred2 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.matrix_linear_le_of_matrix_lem_2 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩
theorem core_arithmetic_eq_lem_12672 : CoreArithmeticNs3740.MatrixLinearNs152 := fun _ => ⟨400, by norm_num, fun D _ x hx v core_arithmetic_eq_lem_15176 => by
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
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • core_arithmetic_eq_lem_20642 k⟩
end PureShimura.CoreArithmeticNs3368
