import Proofs.CoreArithmetic.CoreArithmeticNs626CoreArithmeticEq
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs626
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem coeff_eq_lem_976 {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_eq_zero_lem_232, ih, map_pow]; push_cast; ring
theorem core_arithmetic_eq_lem_4394 (convexMeasureDef_422 : IsFinrankEqPred26) (coeff_nat_deg_sum_mem_lem_24 : IsCoeffLePred20) (ptr : IsDetValSumExistsPred) : IsValExistsPred60 := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ matrix_linear_le_of_matrix_lem_2 mp x1 dt o le polynomial_rings_eq_lem_4404 pi pb fx IsPolynomialRingsIffPred36 matrixMatrixDef_222 matrixLinearDef_1608 hσ b
  obtain ⟨c, mvpoly_poly_tot_deg_exists_lem_18⟩ := matrix_linear_le_of_matrix_lem_2.matrix_linear_eq_lem_3254
  obtain ⟨lt, h_eq_hyp_8246, h_step_hyp_35446⟩ := core_arithmetic_eq_zero_lem_1046 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have artin_galois_exists_lem_488 := (coeff_nat_deg_sum_mem_lem_24 T m V p G x I τ c).1 mvpoly_poly_tot_deg_exists_lem_18
  have schemesCurvesDef_654 : ∀ i, m.z i ∈ T.polynomial_rings_exists_lem m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have h_step_hyp_8540 : ω ∈ V := (linear_recurrence_mem_of_coeff_val_lem V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have h_mem_hyp_2952 : π ∈ AlgebraicNumbers := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine abelian_heights_eq_lem_20 V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (artin_galois_exists_lem_488 _ _) (mul_mem (mvpoly_poly_tot_deg_exists_lem_18 _) (artin_galois_exists_lem_488 _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (IsPolynomialRingsIffPred36 _ _) (mul_mem (c.1.1 _) (IsPolynomialRingsIffPred36 _ _))) (ite_mem.2 ⟨fun _ => h_step_hyp_8540, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, coeff_eq_zero_lem_232, coeff_eq_lem_976, c.2.2.1, matrix_linear_le_of_matrix_lem_2.pb.1 x, matrix_linear_le_of_matrix_lem_2.pb.2, x1,
      coeff_exists_lem_76 c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (polynomial_rings_eq_lem_4404 _ (core_arithmetic_mem_lem_118 (le.trans inf_le_left)
      (zmodZmodDef_140 m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((matrix_linear_le_of_matrix_lem_2.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, matrixLinearDef_510, of_apply, zmodZmodDef_140]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, norm_le_lem_740⟩ := ptr T m V p G s g Φ x I τ A π S matrix_linear_le_of_matrix_lem_2 mp x1 dt o (le.trans inf_le_left) polynomial_rings_eq_lem_4404 pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.polynomialRingsDef_124, inv_smul_smul, T.polynomialRingsDef_124] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at norm_le_lem_740
  have h_step_hyp_23610 : ∀ f ∈ T.polynomial_rings_exists_lem A, PolynomialRingsNs1006 V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (matrix_linear_mem_lem_698 (norm_le_lem_740 f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have matrix_linear_mem_lem_1776 : ∀ i, m.z i ∈ T.polynomial_rings_exists_lem A := fun i a k => schemesCurvesDef_654 i a (le k).1
  have matrix_linear_ne_zero_lem_38 : ∀ i, PolynomialRingsNs1006 V (τ (m.z i)) := fun i => polynomial_rings_eq_lem_4404 _ (core_arithmetic_mem_lem_118 (le.trans inf_le_left) (zmodZmodDef_140 m V i).2)
  have matrix_linear_mem_lem_616 : ∀ i, Θ (m.z i) ∈ T.polynomial_rings_exists_lem A := fun i a k => core_arithmetic_eq_lem_25726 convexMeasureDef_422 pb (schemesCurvesDef_654 i _ (le k).2)
  have mvpoly_poly_ideal_mem_lem_34 : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using matrixMatrixDef_222 _ (h_step_hyp_23610 _ (matrix_linear_mem_lem_1776 i) (matrix_linear_ne_zero_lem_38 i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (mvpoly_poly_tot_deg_exists_lem_18 i)) h_mem_hyp_2952))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (matrix_linear_mem_lem_698 (mvpoly_poly_ideal_mem_lem_34 i)) (h_step_hyp_23610 _ (matrix_linear_mem_lem_1776 i) (matrix_linear_ne_zero_lem_38 i))
  have h_mem_hyp_996 := fun i => h_step_hyp_23610 _ (matrix_linear_mem_lem_616 i) (IsPolynomialRingsIffPred36 i)
  have linear_recurrence_eq_lem_486 : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.matrix_linear_mem_lem_1776 i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.matrix_linear_mem_lem_1776 i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.matrix_linear_mem_lem_1776 i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ h_eq_hyp_8246, ← map_mul, hu, hu, mul_div_cancel₀ _ h_eq_hyp_8246, mul_div_cancel₀ _ h_eq_hyp_8246, map_sub, matrixLinearDef_1608, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_486 (I 0)
  have linear_recurrence_eq_lem_320 := linear_recurrence_eq_lem_486 (I b.succ)
  have e0 := norm_le_lem_740 _ (matrix_linear_mem_lem_1776 (I 0)) (matrix_linear_ne_zero_lem_38 _)
  have artin_galois_le_lem_2990 := norm_le_lem_740 _ (matrix_linear_mem_lem_1776 (I b.succ)) (matrix_linear_ne_zero_lem_38 _)
  simp only [coeff_exists_lem_76 c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 artin_galois_le_lem_2990
  have sumZmodDef_22 := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (coeff_exists_lem_14 (norm_le_lem_740 _ (matrix_linear_mem_lem_616 (I 0)) (IsPolynomialRingsIffPred36 _)) sumZmodDef_22) (norm_le_lem_740 _ (matrix_linear_mem_lem_616 (I b.succ)) (IsPolynomialRingsIffPred36 _))) (coeff_exists_lem_14 (V.valuation.map_add_lt (mvpoly_poly_ideal_mem_lem_34 (I b.succ)) artin_galois_le_lem_2990) h_step_hyp_8540))
    (coeff_exists_lem_14 (V.valuation.map_add_lt (mvpoly_poly_ideal_mem_lem_34 (I 0)) e0) (mul_mem sumZmodDef_22 h_step_hyp_8540))) (coeff_exists_lem_14 h_step_hyp_35446 (mul_mem h_step_hyp_8540 (sub_mem
      (mul_mem (sV (I b.succ)) (h_mem_hyp_996 (I 0))) (mul_mem (sV (I 0)) (h_mem_hyp_996 (I b.succ)))))))
  simp only [dotProduct, matrixLinearDef_510, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) h_eq_hyp_8246) ?_
  rw [x1] at linear_recurrence_eq_lem_500
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * linear_recurrence_eq_lem_500 - (1 + π * u (Θ (m.z (I 0)))) * linear_recurrence_eq_lem_320

end PureShimura.MatrixLinearNs832.CoreArithmeticNs626
