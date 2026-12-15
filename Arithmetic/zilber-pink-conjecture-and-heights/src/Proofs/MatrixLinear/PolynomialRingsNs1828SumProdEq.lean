import Proofs.MatrixLinear.PolynomialRingsNs1828FinrankSubmoduleLe
import Proofs.PolynomialRings.PolynomialRingsNs1828NormExistsMvpoly
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.MatrixLinear.CoreArithmeticNs3500ArtinGaloisEq
import Proofs.CoreArithmetic.YCoreArithmeticEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs1438Sum340

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric PureShimura.Z.ConvexMeasureSitesNs PureShimura.MatrixLinearNs826.K
open PureShimura.L (artinGaloisDef_1108 matrix_linear_eq_lem_10916 submodule_eq_lem_448 card_abs_eq_lem_4)
open PureShimura.MatrixLinearNs806 (core_arithmetic_le_lem_6248 matrix_linear_eq_lem_4446)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred CoreArithmeticNs1730)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_eq_lem_24950)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs826 (idealIdealDef)
open PureShimura.W (CoreArithmeticNs40)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem mvpolyPolyIdealDef_66)
variable {D : PolynomialRingsNs280} {M w r Δ k : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {V : MatrixLinearNs1520 D.n} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {g : CoreArithmeticNs1920 D.n ℝ}
  {B : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {β β' γ : matrixLinearDef_768 D.n}

theorem sum_prod_eq_lem_94 (h : D.GeneralPosition B x) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : arithmeticAction γ x ∈ arithmeticAction β '' B) : arithmeticAction β '' B = arithmeticAction γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.core_arithmetic_eq_lem_24950, h.2 _ (mul_mem (inv_mem b) g) (by rwa [core_arithmetic_eq_lem_24950, ← e, matrix_linear_eq_lem_4446])]
theorem closed_ne_zero_lem : IsClosed (D.submoduleAbsDef V y) := (matrix_linear_eq_lem_10916 _ _ _ D.mem).2.2.2.1.inter
  ((matrixLinearDef_666 V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem prod_ne_zero_lem_6 (E : CoreArithmeticNs40 D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.core_arithmetic_eq_zero_lem_48 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem norm_sum_le_lem_118 (E : CoreArithmeticNs40 D 3 w z Δ) (M0 : 0 < M) (h : D.ArtinGaloisNs1316 M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (norm_ne_zero_of_mvpoly_poly_lem a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (prod_ne_zero_lem_6 E m) (c y m)⟩
theorem core_arithmetic_eq_lem_236 (matrix_linear_le_lem_842 : PureShimura.F.IsCompactExistsPred) (h : D.ArtinGaloisNs1668 V y) (ge : D.GeneralPosition (D.submoduleAbsDef V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef V y) → x' ∈ D.submoduleAbsDef V y := by
  have fin := ((matrix_linear_le_lem_842 D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (matrix_linear_eq_lem_10916 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := absDef_436 u h
  refine b (arithmeticAction γ '' D.submoduleAbsDef V y) ⟨⟨⟨γ, (((card_abs_eq_lem_4 D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ polynomial_rings_mem_lem_224 u m.1⟩,
    c ▸ closed_ne_zero_lem, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((sum_prod_eq_lem_94 ge (one_mem _) u (by rwa [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248])).trans (L.core_arithmetic_eq_lem_248 _)).le ⟨x', m, e.symm⟩
theorem artinGaloisDef_1548 (red : IsArtinGaloisExistsPred504) (IsProdLePred14 : PureShimura.F.IsAbsLtPred10) (polynomial_rings_eq_lem_4466 : PureShimura.F.IsLinearRecurrenceExistsPred8) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (h : D.ArtinGaloisNs1668 V y) :
    ∃ j, ∃ χ ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 3) j, (∃ x ∈ D.submoduleAbsDef V y, χ x ≠ 0) ∧ ∀ x ∈ D.submoduleAbsDef V y, χ x ≠ 0 → D.GeneralPosition (D.submoduleAbsDef V y) x := by
  obtain ⟨y₀, -, ge⟩ := polynomial_rings_eq_lem_4466 D V y _ h isOpen_univ ⟨y, trivial, polynomial_rings_eq_zero_lem_156 h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => IsProdLePred14 D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Y = arithmeticAction β '' D.submoduleAbsDef V y)
  obtain ⟨j, χ, a, b, e⟩ := artin_galois_exists_lem_6 (matrixLinearDef_1292 D (D.core_arithmetic_eq_of_matrix_lem_476 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (arithmeticAction β '' D.submoduleAbsDef V y ∩ arithmeticAction β' '' D.submoduleAbsDef V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((sum_prod_eq_lem_94 ge (inv_mem v) u (by rw [e, matrix_linear_eq_lem_4446]; exact s.1)).trans
        (sum_prod_eq_lem_94 ge (inv_mem v) u' (by rw [e, matrix_linear_eq_lem_4446]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := absDef_436 u h
    obtain ⟨U', a', e'⟩ := absDef_436 u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← WittSubspaceNs26.closed_eq_lem_28 m.2, ← WittSubspaceNs26.closed_eq_lem_28 m'.2, show D.submoduleAbsDef U x ∩ D.submoduleAbsDef U' x = D.submoduleAbsDef (U ⊓ U') x from Set.ext fun s => by
      simp only [PolynomialRingsNs280.submoduleAbsDef, L.submodule_eq_lem_226, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact polynomial_rings_exists_lem_822 poly_prop_of_coeff_lem_4 al three_pos dvd_rfl (L.matrix_linear_mem_lem_2098 ((val_fld_3436 D _ _ a).1 x m).1 ((val_fld_3436 D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction β x ∈ arithmeticAction β' '' D.submoduleAbsDef V y → arithmeticAction β' '' D.submoduleAbsDef V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (matrixLinearDef_768 D.n)),
      D.IsAbsExistsPred210 (D.submoduleAbsDef V y) {x | D.PolynomialRingsNs6 P c x} | ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Y = arithmeticAction β '' D.submoduleAbsDef V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((card_abs_eq_lem_4 D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : arithmeticAction β x ∈ arithmeticAction (β * γ⁻¹) '' D.submoduleAbsDef V y := ⟨_, s, by rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (matrix_linear_eq_lem_4446 β x).symm⟩
  have : arithmeticAction (γ * β⁻¹) '' (arithmeticAction β '' D.submoduleAbsDef V y) = arithmeticAction (γ * β⁻¹) '' (arithmeticAction (β * γ⁻¹) '' D.submoduleAbsDef V y) := congrArg _ e
  rwa [← L.core_arithmetic_eq_lem_24950, ← L.core_arithmetic_eq_lem_24950, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.core_arithmetic_eq_lem_248] at this

theorem det_norm_le_of_mvpoly_poly_lem (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (c : ComplexAnalyticNs30 D) (E : CoreArithmeticNs40 D 3 w z Δ) (M0 : 0 < M) (a : D.MatrixLinearNs1498) (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D g)
    (fx : ∀ j, g *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j))) {k' f'} (linear_recurrence_eq_lem_476 : 0 < k') (h' : D.ArtinGaloisNs1316 M k' f') (lo : CombinatoricsGraphNs1064.AbelianHeightsNs112 a k' f')
    (h : D.ArtinGaloisNs1316 M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖idealIdealDef D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have IsTensorLiouvilleLePred := a.matrix_linear_exists_lem_198.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => mvpoly_poly_tot_deg_exists_lem_18.2 x (a.matrix_linear_exists_lem_198.2 m)
  obtain ⟨η, val_fld_3528, O, -, h_step_hyp_7668, -, ext⟩ := coreArithmeticDef_1672 D M a _ M0 IsTensorLiouvilleLePred kX
  obtain ⟨Θ, matrix_linear_eq_lem_6810, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (IsTensorLiouvilleLePred.image_of_continuousOn (((L.core_arithmetic_eq_lem_4782 D).1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).1.mono kX))
    ).exists_bound_of_continuousOn (matrix_linear_eq_lem_6810.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) h_step_hyp_7668))
  obtain ⟨C₂, h2⟩ := a.matrix_linear_exists_lem_198.1.exists_bound_of_continuousOn (((CombinatoricsGraphNs1064.P.cont_deriv_eq_lem_2 c (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn (g.map ofReal)).1).mono
    a.matrix_linear_exists_lem_198.2).inv₀ fun x m => (IsAbsPropPred42 cn mvpoly_poly_tot_deg_exists_lem_18 (a.matrix_linear_exists_lem_198.2 m)).1)
  obtain ⟨C₃, matrix_linear_eq_lem_12938, h3⟩ := norm_sum_le_lem_118 E M0 (mul_comm k' w ▸ mvpoly_poly_weighted_homog_eq_lem_16 h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.matrix_linear_exists_lem_198.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have abs_le_lem_1766 := CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 L.core_arithmetic_mem_lem_478 a fun j => I * t j
  have aG := Z.PolynomialRingsNs1000.det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1
  have cm : g.map ofReal * D.e2 (a.sumDef_266 fun j => I * t j) = D.e2 (a.sumDef_266 fun j => I * t j) * g.map ofReal := by
    have := Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_3176 aG (mul_nonsing_inv _ aG.1) (a.sumDef_266 fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.sumDef_266 (fun j => I * t j) = a.sumDef_266 fun j => I * t j by
      rw [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (a.N j))) from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248],
        ← L.matrix_linear_eq_of_matrix_lem_1158, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_9512 L.core_arithmetic_mem_lem_478 m0 abs_le_lem_1766 tr aG).1 (Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 mvpoly_poly_tot_deg_exists_lem_18 tr.1)
  have mvpolyPolyDef_950 := ((cn D).1 _ abs_le_lem_1766 _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 mvpolyPolyDef_950
  rw [(IsAbsPropPred42 cn mvpoly_poly_tot_deg_exists_lem_18 m0).2] at mvpolyPolyDef_950
  have e1 := e _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ m0) (h_step_hyp_7668 ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 val_fld_3528).trans_le (im j))
    ((CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_9512 L.core_arithmetic_mem_lem_478 m0 aG (Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 mvpoly_poly_tot_deg_exists_lem_18 m0) abs_le_lem_1766).2 t1)
  have mvpoly_poly_eq_lem_1986 := h1 (fun j => MatrixLinearNs2372.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.CoreArithmeticNs3500.polynomial_rings_le_lem_230 M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have polynomial_rings_eq_lem_3516 := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have polynomial_rings_exists_lem_690 : ‖D.detDef_26 (D.e2 (a.sumDef_266 fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ linear_recurrence_eq_lem_476.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at polynomial_rings_eq_lem_3516
    rw [mul_pow]
    exact polynomial_rings_eq_lem_3516.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) linear_recurrence_eq_lem_476.ne')) (by positivity))
  unfold idealIdealDef
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (IsAbsPropPred42 cn mvpoly_poly_tot_deg_exists_lem_18 tr.1).1 (IsAbsPropPred42 cn mvpoly_poly_tot_deg_exists_lem_18 m0).1).2 (mvpolyPolyDef_950.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.detDef_26 _ x₀‖]
  exact mul_le_mul mvpoly_poly_eq_lem_1986 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) polynomial_rings_exists_lem_690 k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans mvpoly_poly_eq_lem_1986)

def CoreArithmeticCalculusNs (M w k : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := F ∈ D.IsNormAbsExistsPred8 ∧
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ '' B = B → ∀ y ∈ D.X, F (arithmeticAction γ y) = D.detDef_26 (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.GeneralPosition B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem sum_exists_of_lin_indep_lem (cn : IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (matrix_linear_eq_lem_2250 : CombinatoricsGraphNs1064.Y.IsCoreArithmeticExistsPred194) (mvpoly_poly_ideal_mem_lem_34 : CombinatoricsGraphNs1064.IsSumEventuallyPred) (c : ComplexAnalyticNs30 D) (E : CoreArithmeticNs40 D 3 w z Δ) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M)
    (n : D.ArtinGaloisNs1668 V y) (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D g) (fx : ∀ v ∈ matrixLinearDef_666 V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ '' D.submoduleAbsDef V y = D.submoduleAbsDef V y → g * artinGaloisDef_1108 ℝ γ = artinGaloisDef_1108 ℝ γ * g) (h : D.ArtinGaloisNs1316 M (w * k) f) :
    CoreArithmeticCalculusNs M w k z (D.submoduleAbsDef V y) (idealIdealDef D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) s x (m : x ∈ D.X) => polynomial_rings_eq_lem_3436 cn mvpoly_poly_tot_deg_exists_lem_18 mvpoly_poly_tot_deg_exists_lem_18 u (cm γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, polynomial_rings_iff_lem_290, lo⟩ := matrix_linear_eq_lem_2250 D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖idealIdealDef D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, linear_recurrence_eq_lem_476, h', l⟩ := lo a m; det_norm_le_of_mvpoly_poly_lem cn coreArithmeticDef_1672 c E M0 a mvpoly_poly_tot_deg_exists_lem_18 (fun j => fx _ (L.submodule_iff_lem_144 (b j))) linear_recurrence_eq_lem_476 h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨core_arithmetic_mem_lem_978 cn matrix_linear_eq_lem_10916 submodule_eq_lem_448 c mvpoly_poly_tot_deg_exists_lem_18 h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := polynomial_rings_iff_lem_290 x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, mvpoly_poly_ideal_mem_lem_34, -⟩ := mvpoly_poly_ideal_mem_lem_34 D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 u) (mvpoly_poly_ideal_mem_lem_34 _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (arithmeticAction γ x) = D.detDef_26 (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.polynomial_rings_iff_lem_218 i).2 γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (((card_abs_eq_lem_4 D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem matrix_linear_eq_lem_3486 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (mvpoly_poly_le_of_submodule_lem : Z.CoreArithmeticNs2176) (ry : Z.MvpolyPolyIdealStruct98) (ib : Z.MvpolyPolyIdealStruct8) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (matrix_linear_le_lem_842 : PureShimura.F.IsCompactExistsPred)
    (c : ComplexAnalyticNs30 D) (E : CoreArithmeticNs40 D 3 w z Δ) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (n : D.ArtinGaloisNs1668 V y) (ir : MatrixLinearNs1920 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) (D.submoduleAbsDef V y)) {j χ y₀}
    (c1 : χ ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) j) (sumDef_200 : y₀ ∈ D.submoduleAbsDef V y) (c2 : χ y₀ ≠ 0) (matrix_linear_eq_lem_12938 : ∀ x ∈ D.submoduleAbsDef V y, χ x ≠ 0 → D.GeneralPosition (D.submoduleAbsDef V y) x)
    (h : CoreArithmeticCalculusNs M w k z (D.submoduleAbsDef V y) F) : ∃ j, ∃ H ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) j, ∃ G ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) (j + w * k), (∃ x ∈ D.submoduleAbsDef V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.submoduleAbsDef V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.finrankDef_12.2.1.ne'
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  obtain ⟨hF, law, C, C0, IsMvpolyPolyCardExistsPred10⟩ := h
  have mvpoly_poly_eq_lem_126 : D.submoduleAbsDef V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => core_arithmetic_eq_lem_236 (x := x) matrix_linear_le_lem_842 n
  have schemesCurvesDef_666 := (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b V y n).1
  generalize D.submoduleAbsDef V y = B at *
  have schemesCurvesDef_654 : ∀ i, (z · i) ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) w := fun i => polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (E.polynomial_rings_iff_lem_218 i)
  have matrix_linear_eq_zero_of_norm_lem_2 := G.finrankDef_12.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (mvpoly_poly_eq_lem_126 sumDef_200))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (prod_ne_zero_lem_6 E (mvpoly_poly_eq_lem_126 sumDef_200))
  obtain ⟨T, hT, polynomial_rings_not_lem_24⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (mvpoly_poly_eq_lem_126 sumDef_200)
  obtain ⟨⟨pr, hz, -⟩, linear_recurrence_eq_lem_500⟩ := ((linear_recurrence_eq_lem_500 _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ schemesCurvesDef_666 ⟨y₀, artin_galois_mem_lem_1248 sumDef_200, n0⟩) fun a =>
    (a (mvpolyPolyIdealDef_66 θ c₀ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(closed_iff_lem.1 schemesCurvesDef_666.1).1 m.1, m.2⟩))).1
  rw [hz] at linear_recurrence_eq_lem_500
  have matrixLinearDef_1552 : ∀ x ∈ B, θ x c₀ ≠ 0 → linear_recurrence_le_lem θ c₀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_66 θ c₀ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨artin_galois_mem_lem_1248 m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (linear_recurrence_le_lem θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [matrix_linear_eq_lem_7162, polynomial_rings_eq_of_mvpoly_poly_lem_856 q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ tensorPower G.matrixLinearDef_1292 c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.matrixLinearDef_1292 (tensorPower G.matrixLinearDef_1292 (schemesCurvesDef_654 i₀) K) (schemesCurvesDef_654 i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : IsPolynomialRingsEqPred490 D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (linear_recurrence_le_lem θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have matrix_linear_nonempty_lem_12 : ∀ u ∈ zeroLocus ℂ (mvpolyPolyIdealDef_66 θ c₀ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.GeneralPosition B x ∧ θ x c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := linear_recurrence_eq_lem_500 u m ⟨T, hT, a.2⟩
    have q := core_arithmetic_prop_lem_226 b v (mvpoly_poly_eq_lem_126 s)
    rw [mvpoly_poly_iff_lem_150 q, hp x (mvpoly_poly_eq_lem_126 s)] at a
    exact ⟨x, matrix_linear_eq_lem_12938 x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (core_arithmetic_ne_zero_lem_678 q c₀).1 e, (mvpoly_poly_iff_lem_150 q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.GeneralPosition B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → linear_recurrence_le_lem θ c₀ x' = linear_recurrence_le_lem θ c₀ x →
      Φ (linear_recurrence_le_lem θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 witt_subspace_eq_lem_2272 using fun u (h : ∃ x, D.GeneralPosition B x ∧ θ x c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (mvpoly_poly_eq_lem_126 t1.1) _ (mvpoly_poly_eq_lem_126 m)).1 (matrix_linear_prop_lem_1048 (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (witt_subspace_eq_lem_2272 _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (linear_recurrence_le_lem θ c₀ x) = s at *
    have e1 : θ (arithmeticAction γ s) c₀ = _ * θ s c₀ := (matrix_linear_eq_zero_of_norm_lem_2 c₀).2 γ v s (mvpoly_poly_eq_lem_126 t1.1)
    have e2 : z (arithmeticAction γ s) i₀ = _ * z s i₀ := (schemesCurvesDef_654 i₀).2 γ v s (mvpoly_poly_eq_lem_126 t1.1)
    have ConvexMeasureNs1902 := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 v) m) s (mvpoly_poly_eq_lem_126 t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.detDef_26 (γ.1.map Int.cast) s = J at ConvexMeasureNs1902
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w ConvexMeasureNs1902
    generalize J ^ w = J' at this
    field_simp
  have norm_sum_le_of_compact_lem_2 : ∀ x, D.GeneralPosition B x → θ x c₀ ≠ 0 → ‖Φ (linear_recurrence_le_lem θ c₀ x)‖ ≤ C * ‖fun i => eval (linear_recurrence_le_lem θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (mvpoly_poly_eq_lem_126 a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (IsMvpolyPolyCardExistsPred10 x a) (by positivity)
  obtain ⟨C', hC'⟩ := supp_coeff_le_of_mvpoly_poly_lem_38 a1
  obtain ⟨α, β, h_ne_zero_hyp_1158, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (linear_recurrence_le_lem θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := matrixLinearDef_1552 y₀ sumDef_200 n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (mvpoly_poly_eq_lem_126 sumDef_200)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 polynomial_rings_not_lem_24 i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := matrix_linear_nonempty_lem_12 u m a
    refine ⟨(norm_sum_le_of_compact_lem_2 x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (mvpoly_poly_eq_lem_126 s1.1)).1, (c.bij.2 x (mvpoly_poly_eq_lem_126 s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := mvpoly_poly_le_of_submodule_lem D M _ θ 𝒯 M0 LinearRecurrenceNs110 b c c₀ v mv s2
    have matrix_linear_eq_lem_6810 := fun f (o : D.ComplexAnalyticNs154 f) => (artin_galois_prop_lem_1672 f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((matrix_linear_eq_lem_6810 _ (matrix_linear_eq_zero_of_norm_lem_2 c₀).1.1).inv s2).pow w).mul ((matrix_linear_eq_lem_6810 _ (schemesCurvesDef_654 i₀).1.1).pow K)).pow k).mul (matrix_linear_eq_lem_6810 _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [core_arithmetic_ne_zero_lem_70, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((matrix_linear_eq_lem_6810 _ (matrix_linear_eq_zero_of_norm_lem_2 c₀).1.1).continuousAt.eventually_ne s2),
      ((c.matrix_linear_eq_lem_6810.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902
    obtain ⟨x, r1, r2, rfl⟩ := matrix_linear_nonempty_lem_12 u core_arithmetic_eq_lem_8902 core_arithmetic_exists_lem_182
    have e := witt_subspace_eq_lem_336 ⟨x, mvpoly_poly_eq_lem_126 r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (mvpoly_poly_eq_lem_126 r1.1) _ (c.bij.1 _ matrix_linear_ne_zero_lem_334).1).1 (matrix_linear_prop_lem_1048 r2 core_arithmetic_exists_lem_1208 (congrFun e))
    exact hΦ x r1 r2 _ (polynomial_rings_eq_lem_2634 ⟨γ, core_arithmetic_le_lem_6248 LinearRecurrenceNs110 o, x, r1.1, e'⟩) core_arithmetic_exists_lem_1208 e
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := polynomial_rings_eq_of_inj_lem_26 (a := α) (k := k) ib pr h_ne_zero_hyp_1158 A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := matrix_linear_nonempty_lem_12 u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ norm_sum_le_of_compact_lem_2 x s1 s2
  obtain ⟨cont_eq_lem_28, fa, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ideal_iff_lem_88 G.matrixLinearDef_1292 matrix_linear_eq_zero_of_norm_lem_2 c₀ α
  obtain ⟨CoreArithmeticNs1070, fb, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := ideal_iff_lem_88 G.matrixLinearDef_1292 matrix_linear_eq_zero_of_norm_lem_2 c₀ β
  have hH := mul G.matrixLinearDef_1292 (tensorPower G.matrixLinearDef_1292 (matrix_linear_eq_zero_of_norm_lem_2 c₀) (cont_eq_lem_28 + 1)) (tensorPower G.matrixLinearDef_1292 (schemesCurvesDef_654 i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.matrixLinearDef_1292 polynomial_rings_eq_lem_3516 hH rfl, _, mul G.matrixLinearDef_1292 mvpoly_poly_eq_lem_1986 (mul G.matrixLinearDef_1292 (tensorPower G.matrixLinearDef_1292 (matrix_linear_eq_zero_of_norm_lem_2 c₀) (CoreArithmeticNs1070 + 1 + w * k)) (schemesCurvesDef_654 i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ polynomial_rings_eq_lem_3516 _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => h_ne_zero_hyp_1158 ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ sumDef_200), Q, witt_subspace_eq_lem_336, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((polynomial_rings_exists_lem_690 x a).symm.trans (polynomial_rings_eq_zero_lem_46 polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_126 e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace polynomial_rings_le_lem_1078 := ne_zero_pow (Nat.succ_ne_zero _) polynomial_rings_le_lem_1078
  replace core_arithmetic_le_lem_1400 := ne_zero_pow (Nat.succ_ne_zero _) core_arithmetic_le_lem_1400
  replace matrix_linear_le_lem_2040 := right_ne_zero_of_mul ((polynomial_rings_exists_lem_690 x polynomial_rings_le_lem_1078).symm.trans_ne matrix_linear_le_lem_2040)
  obtain ⟨abelianHeightsDef_526, e⟩ := hβ _ (matrixLinearDef_1552 x m polynomial_rings_le_lem_1078) matrix_linear_le_lem_2040
  obtain ⟨x', r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_nonempty_lem_12 _ (matrixLinearDef_1552 x m polynomial_rings_le_lem_1078) abelianHeightsDef_526
  replace e := ((hΦ x' r1 r2 x m polynomial_rings_le_lem_1078 matrix_linear_le_lem_238.symm).symm.trans (congrArg Φ matrix_linear_le_lem_238)).trans e
  have convexMeasureDef_642 : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero polynomial_rings_le_lem_1078)) (pow_ne_zero _ core_arithmetic_le_lem_1400))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [polynomial_rings_eq_lem_4406 x polynomial_rings_le_lem_1078, polynomial_rings_exists_lem_690 x polynomial_rings_le_lem_1078, ← (eq_div_iff matrix_linear_le_lem_2040).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) polynomial_rings_le_lem_1078
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := core_arithmetic_exists_lem_182 _ (matrixLinearDef_1552 x m polynomial_rings_le_lem_1078) matrix_linear_le_lem_2040 (t / l x)
    rwa [← e, a2 x (mvpoly_poly_eq_lem_126 m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ convexMeasureDef_642] at this

theorem poly_exists_lem_24 (cn : IsDiffAbsExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (matrix_linear_eq_lem_2250 : CombinatoricsGraphNs1064.Y.IsCoreArithmeticExistsPred194) (mvpoly_poly_ideal_mem_lem_34 : CombinatoricsGraphNs1064.IsSumEventuallyPred) (red : IsArtinGaloisExistsPred504) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436)
    (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (val_fld_3346 : PureShimura.F.PolynomialRingsNs1912) (c2 : PureShimura.F.ArtinGaloisNs674) (IsProdLePred14 : PureShimura.F.IsAbsLtPred10) (matrix_linear_le_lem_842 : PureShimura.F.IsCompactExistsPred) (polynomial_rings_eq_lem_4466 : PureShimura.F.IsLinearRecurrenceExistsPred8) (ex : MatrixLinearNs806.IsMatrixLinearIffPred136) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234)
    (mvpoly_poly_le_of_submodule_lem : Z.CoreArithmeticNs2176) (ry : Z.MvpolyPolyIdealStruct98) (ib : Z.MvpolyPolyIdealStruct8) (dg : IsArtinGaloisExistsPred578) (ind : ComplexAnalyticStruct) : IsComplexAnalyticExistsPred34 := by
  intro D w r z Δ M V y y₁ d E M0 LinearRecurrenceNs110 n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ matrixLinearDef_666 (D.cen V), ∀ v ∈ matrixLinearDef_666 V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.matrix_eq_lem_1910, L.matrix_linear_iff_lem_1038.1 a v b, neg_zero]
  have e0 : ∀ v ∈ matrixLinearDef_666 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.matrix_linear_eq_lem_7996, z0 _ m.2 v b])
  have n1 : D.ArtinGaloisNs1668 V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.submodule_iff_lem_144 a)]; exact n.2.2 x a⟩
  have linear_recurrence_eq_lem_476 : ∀ {y y₁}, D.ArtinGaloisNs1668 V y → (∀ v ∈ matrixLinearDef_666 V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → matrixLinearDef_666 V ⊓ D.pp y ≤ matrixLinearDef_666 V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.matrix_linear_mem_of_submodule_lem_232 n.2.2 v a.1)).trans (L.matrix_linear_eq_lem_10982 n.1 a.2)⟩⟩
  have em : D.finrankDef_12 V y = D.finrankDef_12 V y₁ := by rw [PolynomialRingsNs280.finrankDef_12, PolynomialRingsNs280.finrankDef_12, (linear_recurrence_eq_lem_476 n e0).antisymm (linear_recurrence_eq_lem_476 n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, MatrixLinearNs1718, WittSubspaceNs1126⟩ := (ex D _ y₁ ((val_fld_3436 D _ y (core_arithmetic_le_lem_6338 D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D (NormedSpace.exp (ad D.L ℝ Y)) := L.det_mem_lem_16 D Y
  have fx : ∀ v ∈ matrixLinearDef_666 V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.1 _ _).1 0 v ((z0 Y MatrixLinearNs1718 v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ '' D.submoduleAbsDef V y₁ = D.submoduleAbsDef V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * artinGaloisDef_1108 ℝ γ = artinGaloisDef_1108 ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (val_fld_3346 D V y₁).1 n1
    have a := L.matrix_linear_eq_lem_11240 (((card_abs_eq_lem_4 D 3).1 γ).1 u).1 Y
    rw [show artinGaloisDef_1108 ℝ γ *ᵥ Y = Y from (L.submodule_iff_lem_198 (W := LinearMap.eqLocus (artinGaloisDef_1108 ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ matrix_linear_prop_of_prime_lem_26 v) (matrix_linear_eq_lem_8040 γ)).symm.trans ((L.matrix_eq_lem_1592 _ v).trans (congrArg matrix_linear_prop_of_prime_lem_26 ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.matrix_linear_iff_lem_1120.2 fun x q => L.matrix_linear_iff_lem_1120.1 b x (le q)))))) MatrixLinearNs1718] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at WittSubspaceNs1126 mvpoly_poly_tot_deg_exists_lem_18 fx cm
  have ir := (core_arithmetic_le_lem_6338 D V y₁ n1).2.2.2.2.2.2.2.1
  have h_eq_hyp_5044 : MatrixLinearNs1920 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) _ := matrix_linear_exists_lem_1158 ir ⟨_, polynomial_rings_eq_zero_lem_156 m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, sumDef_200, matrix_linear_eq_lem_12938⟩, combinatoricsGraphDef_634⟩ := artinGaloisDef_1548 red IsProdLePred14 polynomial_rings_eq_lem_4466 val_fld_3436 poly_prop_of_coeff_lem_4 al n1
  obtain ⟨δ, -, le, -, -, last⟩ := matrix_linear_exists_lem_906 dg ind core_arithmetic_le_lem_6338 E ⟨M0, LinearRecurrenceNs110, le_rfl, core_arithmetic_le_lem_6248 LinearRecurrenceNs110⟩ n1 dl
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, wd⟩ := E.pos
  refine fun k => matrix_linear_le_lem_828 (matrix_linear_eq_lem_3782 (matrixLinearDef_1292 D _) (matrix_linear_exists_lem_1158 (core_arithmetic_le_lem_6338 D V y n).2.2.2.2.2.2.2.1 ⟨_, polynomial_rings_eq_zero_lem_156 n.1⟩) polynomial_rings_lt_lem_158
    (m := δ * (k + 1) ^ D.finrankDef_12 V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have sum_exists_of_lin_indep_lem := fun i => sum_exists_of_lin_indep_lem cn coreArithmeticDef_1672 matrix_linear_eq_lem_2250 mvpoly_poly_ideal_mem_lem_34 c E M0 LinearRecurrenceNs110 n1 mvpoly_poly_tot_deg_exists_lem_18 fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => matrix_linear_eq_lem_3486 finrankDef_12 mvpoly_poly_le_of_submodule_lem ry ib linear_recurrence_eq_lem_500 poly_prop_of_coeff_lem_4 al matrix_linear_le_lem_842 c E M0 LinearRecurrenceNs110 n1 h_eq_hyp_5044 (polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) c1) sumDef_200 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 (sum_exists_of_lin_indep_lem i)
  have hH := sum_prod_mem_of_mvpoly_poly_lem (matrixLinearDef_1292 D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.submoduleAbsDef V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ sumDef_200)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (h_eq_hyp_5044.2 _ _ _ (h1 i) _ (sum_prod_mem_of_mvpoly_poly_lem (matrixLinearDef_1292 D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.submoduleAbsDef V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      idealIdealDef D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (matrixLinearDef_1292 D _) (h2 i)
      (sum_prod_mem_of_mvpoly_poly_lem (matrixLinearDef_1292 D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (CombinatoricsGraphNs1064.P.artin_galois_lt_of_sum_lem Finset.univ fun i => (CoreArithmeticNs3660 D).smul_mem (sum_exists_of_lin_indep_lem i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := mvpoly_poly_tot_deg_exists_lem_18.1.1
  have witt_subspace_eq_lem_336 := ((cn D).2.1 g mvpoly_poly_tot_deg_exists_lem_18).1.2 x q.1
  have matrix_linear_eq_lem_9940 : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨witt_subspace_eq_lem_336, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, matrix_linear_eq_lem_9940, ← WittSubspaceNs1126])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, idealIdealDef, matrix_linear_eq_lem_9940, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (IsAbsPropPred42 cn mvpoly_poly_tot_deg_exists_lem_18 witt_subspace_eq_lem_336).1)

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
