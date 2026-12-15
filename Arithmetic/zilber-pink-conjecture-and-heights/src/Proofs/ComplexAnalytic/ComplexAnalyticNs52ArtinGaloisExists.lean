import Proofs.ComplexAnalytic.ComplexAnalyticNs52AnalyticDetDeriv
import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.PolynomialRings.PolynomialRingsNs274TensorPower
import Proofs.CoreArithmetic.PolynomialRingsNs1498CoreArithmeticLt
import Proofs.MatrixLinear.PolynomialRingsNs1000Mid
import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.Z.ComplexAnalyticNs52
open PureShimura PureShimura.Z PureShimura.Z.PolynomialRingsNs1498 PureShimura.H Matrix Filter Topology Metric
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)

theorem artin_galois_exists_lem_966 {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : ComplexAnalyticNs6.ComplexAnalyticNs30 D} {v₀ v₁ : LinearRecurrenceNs138 c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (matrix_linear_eq_lem_8048 : IsAnalyticDetDerivLePred i c.N n)
    (det_norm_eq_lem_14 : ∀ t r, CoreArithmeticNs1730 D t → r = ε * normSumProdDef D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, MatrixLinearNs2350 D q α ∧ a * normSumProdDef D θ 𝒯 y ≤ normSumProdDef D θ 𝒯 (matrix_linear_eq_lem_120 D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, CoreArithmeticNs1730 D t →
    ∃ (α : CoreArithmeticNs1920 D.n ℚ) (i₀ : _), MatrixLinearNs2350 D q α ∧ (∀ j, ‖linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (v : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, MatrixLinearNs84 A i (fun w' => linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, MatrixLinearNs84 A i (fun w' => v w' j - v₁ j) w x') ∧ normSumProdDef D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, coreArithmeticDef_2204, -⟩ := PureShimura.Z.PolynomialRingsNs1000.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩ _ ⟨(c.bij.1 _ h₀).1, L.matrix_linear_mem_lem_2534⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [coreArithmeticDef_2204, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ := eventually_nhds_iff_ball.1 (((PureShimura.Z.PolynomialRingsNs1000.matrix_det_eq_lem_218 D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos IsCoreArithmeticExistsPred468, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bij_subset_lem d.1).1.1),
    L.submodule_abs_mem_lem_16 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := det_norm_eq_lem_14 _ _ (PolynomialRingsNs1000.det_eq_lem_216 (PolynomialRingsNs1000.det_eq_lem_216 mvpoly_poly_tot_deg_exists_lem_18 ht) g1) rfl
  have E := core_arithmetic_lt_lem_636 b (mvpoly_poly_tot_deg_exists_lem_18.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736
  refine ⟨α, i₀, d, p2, fun s A v w x hA core_arithmetic_eq_lem_15176 e0 x1 hj => ?_⟩
  subst e0
  have o := core_arithmetic_eq_lem_15176.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (PureShimura.Z.PolynomialRingsNs1000.matrix_det_eq_lem_218 D c g g1 _ h).1.comp core_arithmetic_eq_lem_15176
  have core_arithmetic_le_lem_5742 : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div abelianHeightsDef_526).2 (by linarith)), fun j => polynomial_rings_eq_lem_3314 (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((matrix_linear_eq_lem_8048 s A w _ r 1 _ hA hz abelianHeightsDef_526 r1 le_rfl core_arithmetic_le_lem_5742).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (PureShimura.Z.PolynomialRingsNs1000.matrix_det_eq_lem_218 D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((matrix_linear_eq_lem_8048 s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ core_arithmetic_ne_zero_lem_70 (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (matrix_linear_le_lem_512 u z).trans' (norm_le_pi_norm _ (I j))) core_arithmetic_iff_lem_736 fun j => polynomial_rings_eq_lem_3314 (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, matrix_linear_eq_lem_120]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, matrix_linear_eq_lem_120]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem complex_analytic_exists_lem_74 {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, IsAnalyticDetDerivLePred i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ PolynomialRingsNs274.tensorPower^[2] w := fun w =>
    ⟨_, PolynomialRingsNs274.sqrt_norm_sum_le_lem w, PolynomialRingsNs274.polynomial_rings_le_lem_838 w, PolynomialRingsNs274.sqrt_norm_sum_le_lem _⟩
  refine ⟨_, (IsCoreArithmeticLtPred24 (p := PolynomialRingsNs274.tensorPower^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, matrix_linear_eq_lem_8048 i N⟩
  iterate 2
    obtain ⟨u, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := k w
    exact le_trans (by nlinarith) linear_recurrence_eq_lem_320
  rw [← Function.iterate_mul, core_arithmetic_eq_lem_4466]
  exact (PolynomialRingsNs274.polynomial_rings_le_lem_240 _ _).trans (ack_le_ack (by omega) (polyDef_8 (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem complex_analytic_le_lem_42 : IsNormExistsPred82 := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have polynomial_rings_not_lem_24 := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, det_norm_eq_lem_14⟩ := I.det_norm_eq_lem_14
  obtain ⟨n, convexMeasureDef_106, matrix_linear_eq_lem_8048⟩ := complex_analytic_exists_lem_74 (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, witt_subspace_eq_lem_336, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := artin_galois_exists_lem_966 (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 matrix_linear_eq_lem_8048 det_norm_eq_lem_14 dep
  refine ⟨q, _, B, q0, polynomial_rings_le_lem_1638 g (le_trans (polyDef_8 ?_) (core_arithmetic_le_lem_4240 (by omega) _)), hB⟩
  have l := matrix_linear_le_lem_576 2 (R + i + m)
  have k := (tensorPower (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((core_arithmetic_eq_lem_4466 2 _).ge.trans (card_abs_le_lem_6 g (by omega) _))
  have linear_recurrence_eq_lem_486 : n * (n * m) ≤ _ := Nat.mul_le_mul convexMeasureDef_106 (Nat.mul_le_mul convexMeasureDef_106 ((Nat.le_add_left m _).trans l))
  have linear_recurrence_eq_lem_500 := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) linear_recurrence_eq_lem_486
  generalize A 2 (R + i + m) = u at *
  have linear_recurrence_eq_lem_320 : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have linear_recurrence_eq_lem_844 : q ≤ F^[2] (R + i + m) := witt_subspace_eq_lem_336.trans (g.mono (by omega))
  have linear_recurrence_eq_lem_372 : F (R + i + m) ≤ F^[2] (R + i + m) := polynomial_rings_le_lem_860 g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end PureShimuraBounds.Z.ComplexAnalyticNs52
