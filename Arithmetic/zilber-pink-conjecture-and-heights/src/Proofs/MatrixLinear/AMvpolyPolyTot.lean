import Proofs.CoreArithmetic.ACoreArithmeticMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.A
open Matrix Complex PureShimura.L
open W (IsMvpolyPolyIdealMemPred8 CoreArithmeticNs4008)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 IsCoreArithmeticEqPred2272 norm_mem_lem)
open Z.PolynomialRingsNs1000 (matrix_eq_lem_2484 combinatorics_graph_exists_lem_284)

section
variable {n : ℕ} {L L' : MatrixMatrixSumStruct n} {g g' h : CoreArithmeticNs1920 n ℝ} {a a' : IsPolynomialRingsEqPred490 n ℝ} {m : a ∈ matrix_linear_nonempty_lem_12 L} {m' : a' ∈ matrix_linear_nonempty_lem_12 L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' a')
include i b
lemma Is.mvpoly_poly_tot_deg_exists_lem_18 (r : CoreArithmeticNs1730 ⟨n, L, a, m⟩ h) : CoreArithmeticNs1730 ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (core_arithmetic_eq_lem_15496 r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.matrix_linear_prop_of_mvpoly_poly_lem_2 b m (r.2 _ (i.symm.matrix_linear_prop_of_mvpoly_poly_lem_2 (i.abs_le_of_sum_lem b m m') m' hy))⟩
lemma Is.mvpolyPolySumDef (r : h ∈ CoreArithmeticNs4008 ⟨n, L, a, m⟩) : g * (h * g') ∈ CoreArithmeticNs4008 ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.mvpoly_poly_tot_deg_exists_lem_18 b (connectedComponentIn_subset {g | CoreArithmeticNs1730 ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.prod_mem_of_submodule_lem_12 : ∃ h₀ G G', CoreArithmeticNs1730 ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := combinatorics_graph_exists_lem_284 (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.core_arithmetic_mem_lem_6], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.matrix_linear_eq_lem_6002 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) {f : IsPolynomialRingsEqPred490 n ℝ → ℂ} (k : PolynomialRingsNs280.ComplexAnalyticNs154 ⟨n, L', a', m'⟩ f) : PolynomialRingsNs280.ComplexAnalyticNs154 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.prod_mem_of_submodule_lem_12 (m' := m') b
  simpa only [mulVec_mulVec] using j.artin_galois_prop_lem_1672 (m := m) e (core_arithmetic_eq_lem_6522 matrix_linear_le_lem_368 r k)
lemma Is.polynomial_rings_iff_lem_422 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (f : IsPolynomialRingsEqPred490 n ℝ → ℂ) : PolynomialRingsNs280.ComplexAnalyticNs154 ⟨n, L', a', m'⟩ f ↔ PolynomialRingsNs280.ComplexAnalyticNs154 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.matrix_linear_eq_lem_6002 b matrix_linear_le_lem_368, fun k => by simpa only [i.symm.core_arithmetic_mem_lem_6] using i.symm.matrix_linear_eq_lem_6002 (m := m') (i.abs_le_of_sum_lem b m m') matrix_linear_le_lem_368 k⟩
end

theorem mvpoly_poly_eq_lem_4 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : ArtinGaloisNs3102 := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.abs_le_of_sum_lem b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.core_arithmetic_mem_lem_6 x, fun x _ => i.symm.core_arithmetic_mem_lem_6 x⟩ (fun x => i.matrix_linear_prop_of_mvpoly_poly_lem_2 b m) fun x => i.symm.matrix_linear_prop_of_mvpoly_poly_lem_2 b' m',
    i.euclid_norm_eq_lem_8, i.co, i.polynomial_rings_iff_lem_422 b matrix_linear_le_lem_368, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.prod_mem_of_submodule_lem_12 (m' := m') b
  have mG : ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L a, G *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' a' := fun x => j.matrix_linear_prop_of_mvpoly_poly_lem_2 (by rw [← e]; exact mem_connectedComponentIn m') m
  have convexMeasureDef_464 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have h_mem_hyp_3184 : ∀ h x, IsCardProdExistsPred12 ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = IsCardProdExistsPred12 ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (PolynomialRingsNs280.detDef_26 _ · _) (j.matrix_eq_lem_2710 h)).trans (j.detDef_26 e _ x)
  have h_step_hyp_8276 : ∀ y x, PolynomialRingsNs280.detDef_26 ⟨n, L', a', m'⟩ (tensorKronecker _ (G *ᵥ y)) (G *ᵥ x) = PolynomialRingsNs280.detDef_26 ⟨n, L, a, m⟩ (tensorKronecker _ y) x := fun y x =>
    (congrArg (PolynomialRingsNs280.detDef_26 _ · _) (j.tensorKronecker e y)).trans (j.detDef_26 e _ x)
  have finrankDef_12 : (fun x => IsCardProdExistsPred12 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ PolynomialRingsNs280.IsNormAbsExistsPred8 ⟨n, L, a, m⟩ := by
    have := h_mem_hyp_3184 (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _
  have matrixLinearDef_1292 : ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L a, ‖IsCardProdExistsPred12 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * matrixMatrixDef_4 ⟨n, L', a', m'⟩ (g *ᵥ x) = matrixMatrixDef_4 ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [convexMeasureDef_464]; exact (matrix_norm_eq_lem_10 r (mG x hx)).trans (congrArg norm (h_step_hyp_8276 x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L a, IsCardProdExistsPred12 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← matrixLinearDef_1292 x hx, z]; simp)
  refine ⟨_, finrankDef_12, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨matrixLinearDef_1292 x hx, fun y hy => ?_⟩, fun h₁ h artin_galois_eq_lem_8148 => ⟨?_, ?_, fun matrixLinearDef_284 x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ finrankDef_12.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((matrixLinearDef_1292 x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.matrix_linear_prop_of_mvpoly_poly_lem_2 b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖IsCardProdExistsPred12 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [convexMeasureDef_464, convexMeasureDef_464]
    exact (core_arithmetic_eq_lem_17360 r (mG x hx) (mG y hy)).trans (h_step_hyp_8276 y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from artin_galois_eq_lem_8148, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from artin_galois_eq_lem_8148, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.mvpoly_poly_tot_deg_exists_lem_18 b' k, fun k => e1 ▸ i.mvpoly_poly_tot_deg_exists_lem_18 b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.mvpolyPolySumDef b' k, fun k => e1 ▸ i.mvpolyPolySumDef b k⟩
  have r1 := j.mvpoly_poly_tot_deg_exists_lem_18 (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.mvpoly_poly_tot_deg_exists_lem_18 b' matrixLinearDef_284)
  have t := core_arithmetic_mem_lem_210 r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.core_arithmetic_mem_lem_6, ← matrix_eq_lem_2484, ← mul_assoc G, h_mem_hyp_3184, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from artin_galois_eq_lem_8148, eg, mul_assoc, mul_assoc, j.e, mul_one, matrix_eq_lem_2484] at t
  rw [convexMeasureDef_464]
  exact (core_arithmetic_mem_lem_210 r (mG x hx) _).symm.trans t

theorem matrix_linear_eq_lem_5284 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : ArtinGaloisStruct496 := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := combinatorics_graph_exists_lem_284 hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨core_arithmetic_mem_lem_782 x y, fun c => ?_, ?_, fun g a => core_arithmetic_eq_lem_17360 a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.polynomial_rings_iff_lem_422 (g := 1) (g' := 1) (m := CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) matrix_linear_le_lem_368 f
    simp only [one_mulVec] at this
    rw [IsDiffOnDiffMatrixMemPred2, ← norm_mem_lem hy]
    exact this
  · have k := core_arithmetic_eq_lem_17360 r mvpoly_poly_coeff_le_lem_62 mvpoly_poly_coeff_le_lem_62
    have k' := congrArg ofReal (matrix_norm_eq_lem_10 r mvpoly_poly_coeff_le_lem_62)
    rw [z, norm_mem_lem_10 cn mvpoly_poly_coeff_le_lem_62, mul_assoc, star_def, mul_conj'] at k
    rw [z, show matrixMatrixDef_4 D D.y₀ = 1 from (congrArg norm (norm_mem_lem_10 cn mvpoly_poly_coeff_le_lem_62)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := core_arithmetic_eq_lem_17360 r (r'.2 x hx) mvpoly_poly_coeff_le_lem_62
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, norm_mem_lem_10 cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, derivDef_10 D y x = -((x - y) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, matrix_linear_eq_zero_lem_986, sub_zero], matrix_eq_lem_1636, derivDef_10, euclid_norm_eq_lem_8, PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, matrix_eq_lem_1910 y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : CoreArithmeticNs1730 D (NormedSpace.exp (θ • ad D.L ℝ y)) := matrix_linear_eq_zero_lem_1314 θ y ▸ det_mem_lem_16 D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.artinGaloisDef_152 y) := by
    rw [N.MatrixLinearNs1484.cont_matrix_eq_lem_16, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show mvpoly_poly_eq_lem_10 _ = mvpoly_poly_eq_lem_10 y by
    rw [matrix_linear_eq_of_matrix_lem_1158, c, matrix_linear_eq_lem_11282 (a := 0) (by rw [smul_mulVec, PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_zero_lem_986, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (core_arithmetic_eq_lem_15496 a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (matrix_linear_eq_lem_11282 ?_)
  rw [smul_mulVec, show D.artinGaloisDef_152 y *ᵥ D.co y x = _ from N.CoreArithmeticNs322.matrix_eq_zero_lem_152 (N.CoreArithmeticNs322.convexMeasureDef_696 hy) (((core_arithmetic_eq_lem_4782 D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end PureShimura.CoreArithmeticNs3740.A
