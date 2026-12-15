import Proofs.MatrixLinear.MatrixLinearNs1982CoreArithmeticLe
import Proofs.ComplexAnalytic.MatrixLinearNs1982AnalyticExists6
import Proofs.CoreArithmetic.PolynomialRingsNs1000MatrixLinearNe
import Proofs.MatrixLinear.CoreArithmeticNs3500ArtinGaloisEq
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064.P
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred idealIdealDef matrixMatrixDef_4)
open PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
open W (IsPolynomialRingsNeZeroPred SchemesCurvesNs450 artin_galois_iff_lem_86)
variable {D : PolynomialRingsNs280}

theorem core_arithmetic_iff_lem_556 {Γ : Subgroup (matrixLinearDef_768 D.n)} {k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ D.IsNormAbsExistsPred8 ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y := by
  have : SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.matrix_eq_lem_870).trans (one_mulVec y)
  simp only [CoreArithmeticStepNs2, TensorLiouvilleNs16, this, mul_one, one_mul, forall_const]
  rfl
theorem norm_le_lem_756 (cn : IsDiffAbsExistsPred) (a : D.MatrixLinearNs1498) {ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.sumDef_266 fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set →
      ‖ψ (arithmeticAction γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, constantZero, hB⟩ := CombinatoricsGraphNs1064.Y.norm_exists_lem_68 a cn
  obtain ⟨C₁, C1, h1⟩ := Z.CoreArithmeticNs3500.ArtinGaloisStruct2 a
  obtain ⟨C₂, h2⟩ := Z.PolynomialRingsNs1000.matrix_linear_ne_zero_lem_22 cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 polynomial_rings_not_lem_24 y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 L.core_arithmetic_mem_lem_478 a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, CombinatoricsGraphNs1064.Y.card_exists_lem_116 L.core_arithmetic_mem_lem_478 (a.matrix_linear_exists_lem_198.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.matrix_linear_exists_lem_198.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.matrix_linear_exists_lem_198.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) constantZero)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul polynomial_rings_not_lem_24 (pow_le_pow_right₀ (matrix_linear_le_lem_14 y) n1) (by positivity) n.cast_nonneg

theorem core_arithmetic_eq_lem_25296 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (tensor_liouville_eq_lem_38 : H.IsCoreArithmeticExistsPred310) : IsMatrixLinearExistsPred346 := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [core_arithmetic_iff_lem_556] at hf hg ⊢
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have h_step_hyp_5834 := (core_arithmetic_eq_lem_1398 cn matrix_linear_le_lem_368 L.card_abs_eq_lem_4 D).2.2
  have artinGaloisDef_260 : ∀ {γ}, γ ∈ Γ → IsMatrixLinearEqPred634 D.L D.y₀ γ := fun h => combinatorics_graph_le_lem_676 (lv.1 h)
  have sum_eq_lem_1098 : ∀ {γ}, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∀ y ∈ D.X, idealIdealDef D γ (k + k') f y = idealIdealDef D γ k φ y * idealIdealDef D γ k' g y := fun a y hy => by
    rw [idealIdealDef, idealIdealDef, idealIdealDef, e _ (polynomial_rings_mem_lem_578 a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * φ y := fun γ m y hy => (norm_iff_lem_64 cn (artinGaloisDef_260 m) hy).1
    (schemes_curves_eq_zero_of_diff_on_diff_lem c (complex_analytic_eq_lem_1024 cn c (artinGaloisDef_260 m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (norm_iff_lem_64 cn (artinGaloisDef_260 m) hy).2 (hf.2 γ m y hy), sum_eq_lem_1098 (artinGaloisDef_260 m) y hy, (norm_iff_lem_64 cn (artinGaloisDef_260 m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have tensorPower : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w * u y) → ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs922 (idealIdealDef D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [matrix_linear_eq_lem_588 cn (combinatorics_graph_le_lem_676 (pow_mem m _)) hy, ← combinatorics_graph_exists_lem_2 cn (artinGaloisDef_260 p) (combinatorics_graph_le_lem_676 d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, matrixLinearDef_1292, polynomial_rings_iff_lem_290⟩ := tensor_liouville_eq_lem_38 D
  have : Finite (D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := combinatorics_graph_le_lem_676 d
    obtain ⟨S, hS⟩ := core_arithmetic_eq_zero_lem_48 a cn c Y.factorial_pos (complex_analytic_eq_lem_1024 cn c t hφ) ((h_step_hyp_5834 _ _ f t).1 hf.1) ((h_step_hyp_5834 _ _ g t).1 hg.1) (tensorPower φ k l _ d)
      (tensorPower f _ hf.2 _ d) (tensorPower g _ hg.2 _ d) (sum_eq_lem_1098 t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (schemesCurvesDef_654 cn t hx).1)⟩) s b (matrixLinearDef_1292 a ha)
    exact norm_le_lem_756 cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ →
      arithmeticAction γ y ∈ a.set → ‖idealIdealDef D (q.out⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 3) k φ (arithmeticAction γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := norm_exists_lem_42 (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := polynomial_rings_iff_lem_290 y hy
  obtain ⟨h, artin_galois_eq_lem_8148⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (combinatorics_graph_le_lem_676 m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 3) : matrixLinearDef_768 D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [artin_galois_eq_lem_8148, matrix_linear_eq_lem_588 cn (combinatorics_graph_le_lem_676 m) hy, (norm_iff_lem_64 cn (artinGaloisDef_260 hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (combinatorics_graph_le_lem_676 m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
