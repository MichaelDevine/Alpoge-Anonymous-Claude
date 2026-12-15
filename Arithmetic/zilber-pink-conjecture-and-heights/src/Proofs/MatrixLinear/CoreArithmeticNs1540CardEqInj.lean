import Proofs.CoreArithmetic.CoreArithmeticNs1540MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.CoreArithmeticNs1540
open Matrix Filter Topology Metric CoreArithmeticNs192.MatrixLinearNs1270
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_248 core_arithmetic_eq_lem_24950 matrix_eq_lem_372 schemesCurvesDef_654 matrix_linear_le_lem_14)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
theorem card_eq_of_inj_abs_lem {G ι : Type} [Fintype ι] (z : G → ι → ℤ) (hz : Function.Injective z) (ρ : G → ℝ) (C : ℝ) (c : ℕ)
    (h1 : ∀ γ, 1 ≤ ρ γ) (h : ∀ γ i, |(z γ i : ℝ)| ≤ C * ρ γ ^ c) : Summable fun γ => (ρ γ)⁻¹ ^ (c * (Fintype.card ι + 2)) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Option ι)))
  let w : G → L := fun γ => ⟨fun i => ((i.elim 1 (z γ) : ℤ) : ℝ),
    ((Pi.basisFun ℝ (Option ι)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨_, rfl⟩⟩
  have hw : Function.Injective w := fun γ δ e => hz (funext fun i =>
    Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val e) (some i)))
  have hr : Module.finrank ℤ L < Fintype.card ι + 2 :=
    lt_of_le_of_lt (finrank_range_le_card (R := ℤ) (Pi.basisFun ℝ (Option ι))) (by rw [Fintype.card_option]; omega)
  have hs := ((ZLattice.summable_norm_pow_inv (L := L) _ hr).comp_injective hw).mul_left ((1 + |C|) ^ (Fintype.card ι + 2))
  refine hs.of_nonneg_of_le (fun γ => by have := h1 γ; positivity) fun γ => ?_
  have a1 := h1 γ
  have a2 := one_le_pow₀ (n := c) a1
  have a3 : 1 ≤ ‖w γ‖ := le_trans (by simp [w]) (norm_le_pi_norm (w γ).1 none)
  have polynomial_rings_le_lem_1128 : ‖w γ‖ ≤ (1 + |C|) * ρ γ ^ c := (pi_norm_le_iff_of_nonneg (x := (w γ).1) (by positivity)).2 (by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans a2)
    rintro (_ | i)
    · exact le_trans (by simp [w]) (one_le_mul_of_one_le_of_one_le (by simp) a2)
    · exact (h γ i).trans (by linarith))
  rw [pow_mul, Function.comp, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rwa [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
theorem abs_sum_le_lem_178 (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (m : ℕ) => ∀ d ≤ n, Summable fun A : CoreArithmeticNs1920 d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : CoreArithmeticNs1920 d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  have h := fun d => card_eq_of_inj_abs_lem (fun (A : CoreArithmeticNs1920 d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨n * n + 2, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (by rw [one_mul, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul l l) 2)⟩
theorem matrix_linear_eq_lem_3394 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : MatrixLinearNs1218 := fun n => by
  obtain ⟨m, abs_sum_le_lem_178⟩ := abs_sum_le_lem_178 n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b IsNormNormLePred => ?_⟩
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := CombinatoricsGraphNs1064.P.norm_abs_exists_lem_24 (D := D) L.matrix_linear_eq_lem_10916
  obtain ⟨u, hu, h1⟩ : ∃ u : D.core_arithmetic_eq_of_matrix_lem_476 M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((abs_sum_le_lem_178 _ l).comp_injective (i := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (matrix_linear_le_lem_14 _) (matrix_linear_le_lem_14 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (combinatorics_graph_le_lem_676 γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : CombinatoricsGraphNs D.X (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => arithmeticAction γ.1) (fun γ => D.detDef_26 (IsAbsPropPred2 D γ.1)) (fun y => √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 γ.2) u, fun y _ => core_arithmetic_eq_lem_248 y, fun γ δ y u => ⟨core_arithmetic_eq_lem_24950 _ _ y,
      (congrArg (D.detDef_26 · y) (matrix_eq_lem_372 γ.1 δ.1)).trans ((schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, matrix_linear_le_lem_14 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, D.ComplexAnalyticNs154 (CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h) := fun γ => CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_998 c (combinatorics_graph_le_lem_676 γ.2) ⟨hh, C, a, b⟩).1
    (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _).1 (fun y hy => (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 γ.2) hy).1) k
  have IsMvpolyPolyCardExistsPred10 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)), fun y hy => by
      obtain ⟨matrixLinearDef_936, g1, -, g2, -⟩ := g y hy
      have linear_recurrence_eq_lem_486 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (matrix_linear_le_lem_14 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (matrix_linear_le_lem_14 y)) m)))) PolynomialRingsNs1206))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one matrixLinearDef_936.le g1 two_ne_zero)) matrixLinearDef_936.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := core_arithmetic_eq_lem_244 K hu h1 PolynomialRingsNs1206 hE
  exact ⟨⟨(CombinatoricsGraphNs1064.P.sum_mem_of_norm_lem_2 c ho (hu.mul_left _) IsMvpolyPolyCardExistsPred10).1, fun γ i y hy => K.schemes_curves_eq_lem_2 k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => primeIntegralPrimeDef_4 c ho (hu.mul_left _) IsMvpolyPolyCardExistsPred10 hy e⟩
end PureShimura.CoreArithmeticNs3740.CoreArithmeticNs1540
