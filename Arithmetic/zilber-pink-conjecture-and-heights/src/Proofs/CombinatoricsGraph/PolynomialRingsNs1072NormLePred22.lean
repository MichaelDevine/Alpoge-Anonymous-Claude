import Proofs.MatrixLinear.PolynomialRingsNs1072MatrixEq1324

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Metric Polynomial PureShimura.L
open PureShimura.PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {D : PolynomialRingsNs280} {V : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}

def IsNormLePred22 {n : ℕ} (G : CoreArithmeticNs1920 n ℤ[X]) (q : ℤ[X]) (s : ℂ) : CoreArithmeticNs1920 n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def CombinatoricsGraphNs470 (N : ℝ) (M : CoreArithmeticNs1920 D.n ℂ) : Prop := ∃ (α : CoreArithmeticNs1920 D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ MatrixLinearNs2466 D N' α ∧ polynomial_rings_eq_of_matrix_lem_166 α = M ∧ ∀ x, x - y ∈ matrixLinearDef_666 V → submoduleMatrixMatrixDef_2 α *ᵥ x - y ∈ matrixLinearDef_666 V
section
variable {a : IsPolynomialRingsEqPred490 D.n ℤ} {Y μ : ℕ} {G : CoreArithmeticNs1920 D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : AbelianHeightsNs410 D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem polynomial_rings_exists_lem_196 {m : ℕ} (l : Fin m) : ConvexMeasureNs1988 (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => IsNormLePred22 G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    norm_le_lem_490 hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, IsNormLePred22 G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : CoreArithmeticNs1920 D.n ℤ) i j : ℤ) : ℂ) = (1 : CoreArithmeticNs1920 D.n ℂ) i j := fun i j => by simp [one_apply]
  have ideal_zmod_eventually_lem : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : CoreArithmeticNs1920 D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.mvpoly_poly_ideal_eq_zero_lem_10.1 i j)
  have mvpolyPolyDef_950 : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : CoreArithmeticNs1920 D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.mvpoly_poly_ideal_eq_zero_lem_10.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : CoreArithmeticNs1920 D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have MatrixLinearNs2180 : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (matrix_linear_le_lem_538 (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, absDef_20, absDef_20, ideal_zmod_eventually_lem, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((polynomial_rings_le_lem_12 q).fun_inv ((absDef_20 q).trans_ne q0)).fun_mul (polynomial_rings_le_lem_12 (G i j))).congr_deriv (by
      simp only [absDef_20, ideal_zmod_eventually_lem, mvpolyPolyDef_950]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem combinatorics_graph_prop_of_norm_lem_6 (o : D.ArtinGaloisNs1668 V y) (ha : submoduleDef_248 a ∈ V) (ν : ℕ) {Q : ℕ} (CoreArithmeticNs3418 : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    CombinatoricsGraphNs470 V y ((Q ^ Y * T) ^ 2) (IsNormLePred22 G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨matrix_linear_mem_lem_1776, lo⟩ := norm_le_lem_490 hq hT h.sz.2.1 hz
  have up := matrix_linear_le_lem_538 hq hT matrix_linear_mem_lem_1776
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← matrix_linear_eq_lem_9626] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := abs_le_of_coeff_nat_deg_lem_6 hq.1 ν CoreArithmeticNs3418
  choose A hA using fun i j => abs_le_of_coeff_nat_deg_lem_6 (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν CoreArithmeticNs3418
  have linear_recurrence_eq_lem_476 : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 CoreArithmeticNs3418.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 linear_recurrence_eq_lem_476) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => core_arithmetic_prop_of_tendsto_lem_2 o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, matrix_linear_eq_lem_9626, matrix_linear_eq_lem_9626, ← c]
    rfl
end
theorem IsProdNeZeroPred4 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → CoreArithmeticNs1920 D.n ℂ} (h : ∀ l, ConvexMeasureNs1988 δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, ConvexMeasureNs1988 δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, CombinatoricsGraphNs470 V y N (F l z)) → CombinatoricsGraphNs470 V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [matrix_eq_lem_870, one_mulVec]⟩⟩
    · show submoduleMatrixMatrixDef_2 1 *ᵥ y ∈ D.X
      rwa [matrix_eq_lem_870, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := r l
    obtain ⟨β, N₂, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul polynomial_rings_eq_lem_4406, by rw [matrix_eq_lem_2202, a3, polynomial_rings_eq_lem_3516], fun x hx => by rw [matrix_eq_lem_2850, ← mulVec_mulVec]; exact polynomial_rings_le_lem_1128 _ (polynomial_rings_exists_lem_690 x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 mvpoly_poly_eq_lem_1986 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
