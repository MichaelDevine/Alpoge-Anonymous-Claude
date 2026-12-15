import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearEq
import Proofs.CoreArithmetic.PolynomialRingsNs1072CoreArithmeticEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Complex Metric PureShimura.L PureShimura.Z.PolynomialRingsNs1000
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
local notation "AlgClosureLoc4" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : PolynomialRingsNs280}
theorem matrix_linear_exists_of_norm_abs_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (c : ComplexAnalyticNs30 D) (_ : D.n ≤ submoduleAbsDef_18) (_ : c.N ≤ submoduleAbsDef_18) (IsNormAbsLtPred : PureShimuraBounds.MatrixLinearNs2236.IsCoreArithmeticExistsPred92 D submoduleAbsDef_18 c) (hS : ∀ g, CoreArithmeticNs1730 D g → ∀ i j,
    |g i j| ≤ submoduleAbsDef_18 * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ submoduleAbsDef_18 * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ submoduleAbsDef_18) :
    ∃ k ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun _ : True => core_arithmetic_exists_lem_302 c) k := by
  obtain ⟨Φ, T, ε0, K0, det_deriv_ne_zero_lem, h_step_hyp_3234, val_fld_4082, h_step_hyp_42812⟩ := IsNormAbsLtPred
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  obtain ⟨k, linear_recurrence_eq_lem_486, hk⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5634 (4 * AlgClosureLoc4 ^ 2 + 2 * (D.n * (submoduleAbsDef_18 * AlgClosureLoc4) * (D.n * (D.n * (2 * AlgClosureLoc4 ^ 2) + 1) ^ D.n * (submoduleAbsDef_18 * AlgClosureLoc4))) *
    (4 * AlgClosureLoc4 ^ 2) * (submoduleAbsDef_18 + submoduleAbsDef_18 * AlgClosureLoc4) + D.n * (D.n.factorial * AlgClosureLoc4 ^ D.n) * (D.n * (submoduleAbsDef_18 * AlgClosureLoc4) * (c.N * submoduleAbsDef_18 *
      (AlgClosureLoc4 * (c.N * (c.N.factorial * (6 * AlgClosureLoc4) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at linear_recurrence_eq_lem_486
  refine ⟨k, linear_recurrence_eq_lem_486.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun κ _ θ V y E Y m a E2 h core_arithmetic_le_lem_1694 MatrixLinearNs1718 mvpolyPolySumDef_62 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have CoreArithmeticNs3744 : 1 ≤ E := one_le_two.trans E2
  have PolynomialRingsNs1206 : 0 < E := one_pos.trans_le CoreArithmeticNs3744
  have CoreArithmeticNs2152 : 0 < E ^ k := pow_pos PolynomialRingsNs1206 k
  generalize E ^ k = W at hk CoreArithmeticNs2152 ⊢
  obtain ⟨g, g', mvpoly_poly_tot_deg_exists_lem_18, ra', e, hg⟩ := combinatorics_graph_exists_lem_284 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (submoduleAbsDef_18 : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (submoduleAbsDef_18 : ℝ) * E := fun i j => by
    have s := hS g mvpoly_poly_tot_deg_exists_lem_18 i j
    have t := mul_le_mul (le_refl (submoduleAbsDef_18 : ℝ)) core_arithmetic_le_lem_1694 (by positivity) K0.le
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) MatrixLinearNs1718 2
  obtain ⟨P, IsCombinatoricsGraphLePred42, h_eq_hyp_1870⟩ := IsProdNeZeroPred4 (V := V) (y := y) (fun l => polynomial_rings_exists_lem_196 (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at IsCombinatoricsGraphLePred42 h_eq_hyp_1870
  have IsAbsSumIffPred2 := (ConvexMeasureNs1988.const (by positivity) fun i j => (gb i j).2).mul ((IsCombinatoricsGraphLePred42.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) mvpolyPolySumDef_62))).mul (ConvexMeasureNs1988.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [MatrixLinearNs2814.matrix_linear_eq_lem_11628 (det_eq_lem_268 ra'.1).2 (matrix_eq_lem_1016 e'), sum_mem_lem_2116, mul_assoc]
    simp only [matrix_linear_eq_zero_lem_1314]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, matrix_eq_lem_1016 e', eA] at IsAbsSumIffPred2
  have MatrixLinearNs1918 := IsAbsSumIffPred2.IsMvpolyPolyCardExistsPred10.1
  generalize D.n * ((submoduleAbsDef_18 : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((submoduleAbsDef_18 : ℝ) * E)) = R at IsAbsSumIffPred2 hk MatrixLinearNs1918
  obtain ⟨i₀, I₀, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hu g mvpoly_poly_tot_deg_exists_lem_18 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => linear_recurrence_le_lem θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 wittMvpolyPolyDef_84
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v core_arithmetic_eq_lem_15176 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (linear_recurrence_le_lem θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (core_arithmetic_eq_lem_20322 v core_arithmetic_eq_lem_15176).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (submoduleAbsDef_18 : ℝ)⁻¹⁻¹ := by positivity
  have matrix_linear_le_lem_2088 : 0 ≤ (submoduleAbsDef_18 : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : ℝ, J = D.n * ((submoduleAbsDef_18 : ℝ) * E) * (c.N * (submoduleAbsDef_18 : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have ConvexMeasureNs1902 : 0 ≤ J := by rw [matrix_eq_zero_lem_168]; positivity
  have matrix_linear_lt_lem_352 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (submoduleAbsDef_18 : ℝ)⁻¹⁻¹ + (submoduleAbsDef_18 : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [matrix_eq_zero_lem_168, inv_inv]; ring) hk
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := val_mem_lem IsAbsSumIffPred2 (by positivity) ε0 K0 det_deriv_ne_zero_lem h_step_hyp_3234 (inv_pos.2 PolynomialRingsNs1206) u1.differentiableOn CoreArithmeticNs2152 (by rw [inv_inv]; linarith only [hk, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, matrix_linear_lt_lem_352])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(val_fld_4082 _).1, hΛ] at matrix_linear_eq_lem_12938
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact MatrixLinearNs806.Ab.core_arithmetic_eq_lem_6354 h.1 x
    have p2 := MatrixLinearNs806.Ab.matrix_eq_lem_1880 ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have core_arithmetic_ne_zero_lem_70 : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(val_fld_4082 _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, matrix_eq_lem_1016 e, one_mulVec]
    have mvpoly_poly_eq_lem_1986 := norm_le_of_matrix_lem_16 (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have polynomial_rings_eq_lem_4406 := norm_le_of_matrix_lem_16 K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have polynomial_rings_eq_lem_3516 := deriv_norm_le_of_diff_on_diff_lem_10 CoreArithmeticNs3744 u1.differentiableOn ub wittMvpolyPolyDef_84 (T (g'.map ofReal *ᵥ ξ))
    rw [core_arithmetic_ne_zero_lem_70, Fintype.card_fin] at mvpoly_poly_eq_lem_1986
    rw [Fintype.card_fin] at polynomial_rings_eq_lem_4406
    rw [hΛ] at polynomial_rings_eq_lem_3516
    exact (mvpoly_poly_eq_lem_1986.trans (mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_4406.trans (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (by positivity))) (by positivity))).trans_eq
      (by rw [matrix_eq_zero_lem_168]; ring)
  obtain ⟨I', hI⟩ := norm_exists_of_finrank_submodule_lem _ (finrank_eq_lem_104 h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.finrankDef_12 V y : ℝ) ≤ D.n := Nat.cast_le.2 ((finrank_eq_lem_104 h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (polynomial_rings_eq_lem_74 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', mvpolyPolySumDef_62,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q CoreArithmeticNs3418 hz => ?_⟩
  · obtain ⟨ξ, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := hI τ
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := combinatorics_graph_eq_of_finrank_lem CoreArithmeticNs3744 mvpolyPolySumDef_62 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 CoreArithmeticNs2152))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((matrix_linear_eq_lem_12938 w).trans (congrArg Λ abelianHeightsDef_260))).trans core_arithmetic_le_lem_5742), complexAnalyticDef_38.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_5916.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) ConvexMeasureNs1902)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, matrix_linear_le_lem_2088]) (norm_nonneg τ)
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := c1 _ hz
  obtain ⟨α, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := h_eq_hyp_1870 _ _ fun l => combinatorics_graph_prop_of_norm_lem_6 (hc l) hT h (ha l).1 (ν l) CoreArithmeticNs3418
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt matrix_linear_mem_lem_1776)
  have artin_galois_eq_lem_8148 : (g' * (submoduleMatrixMatrixDef_2 α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [matrix_eq_lem_2484, matrix_eq_lem_2484, ← convexMeasureDef_106, show (submoduleMatrixMatrixDef_2 α).map ofReal = polynomial_rings_eq_of_matrix_lem_166 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (h_step_hyp_42812 _ (det_eq_lem_216 ra' (det_eq_lem_216 polynomial_rings_not_lem_24.mvpoly_poly_tot_deg_exists_lem_18 mvpoly_poly_tot_deg_exists_lem_18)) (by rwa [artin_galois_eq_lem_8148]))
  beta_reduce at p
  rw [artin_galois_eq_lem_8148, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (core_arithmetic_eq_lem_20322 _ matrix_linear_mem_lem_616).1
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 CoreArithmeticNs3418)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le CoreArithmeticNs1878 (one_le_pow₀ CoreArithmeticNs3744))) mvpolyPolySumDef_62).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352]) (by positivity)) 2) _)), polynomial_rings_not_lem_24, polynomial_rings_le_lem_1608 y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem matrix_linear_lt_lem_152 {m c : ℕ} (matrixLinearDef_1292 : PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExpExistsPred4 => h m) c) : PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExpExistsPred4 => mvpoly_poly_diff_on_exists_lem_4 h m) c := by
  refine fun e j Q W Ψ Φ CoreArithmeticNs1616 d b r h hQ z => abs_eq_zero_lem h fun τ => ?_
  have CoreArithmeticNs2152 : 0 < W := one_pos.trans_le CoreArithmeticNs1616
  have CoreArithmeticNs3418 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have CoreArithmeticNs1878 : (Q : ℂ) ≠ 0 := by exact_mod_cast CoreArithmeticNs3418.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (mvpolyPolyIdealDef_66 (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [mvpoly_poly_tot_deg_eq_zero_lem_18]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ CoreArithmeticNs1878, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) CoreArithmeticNs3418.le
  have CoreArithmeticNs3744 : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have ideal_zmod_eventually_lem : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ CoreArithmeticNs3418, inv_mul_eq_div, lt_div_iff₀ CoreArithmeticNs2152]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) CoreArithmeticNs3744).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ CoreArithmeticNs1616 three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 ideal_zmod_eventually_lem (by positivity)))
  have P0 := matrixLinearDef_1292 j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((mvpoly_poly_tot_deg_le_lem_96 _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := deriv_norm_le_lem_8 (inv_pos.2 CoreArithmeticNs2152) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) CoreArithmeticNs2152.le) 2) (by norm_num))) CoreArithmeticNs2152.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ CoreArithmeticNs1878, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 CoreArithmeticNs3418.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ CoreArithmeticNs3418,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ideal_zmod_eventually_lem (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix MvPolynomial Metric
local notation "AlgClosureLoc4" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : PolynomialRingsNs280}
theorem matrix_linear_exists_lem_1346 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrixLinearDef_1292 : ∀ e, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExpExistsPred4 => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ submoduleAbsDef_18) (_ : D.n ≤ submoduleAbsDef_18) :
    ∃ c ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExpExistsPred4 => mvpoly_poly_exp_eq_zero_lem (D := D) h k₀) c := by
  have h0 := fun m => matrix_linear_lt_lem_152 (matrixLinearDef_1292 m)
  obtain ⟨c, linear_recurrence_eq_lem_486, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5634 (k₀ + D.n * (2 * (AlgClosureLoc4 * (12 + 3 * AlgClosureLoc4 + 2 * AlgClosureLoc4 + AlgClosureLoc4 ^ (2 * D.n + 3) + 1) + AlgClosureLoc4)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at linear_recurrence_eq_lem_486
  refine ⟨c, linear_recurrence_eq_lem_486.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun κ θ V y e X W Y PolynomialRingsNs1210 h_step_hyp_8298 CoreArithmeticNs1616 h_exp_le_hyp_124 ⟨m, I, Ψ, mvpolyPolySumDef_62, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have ideal_zmod_eventually_lem : (0 : ℝ) ≤ j := j.cast_nonneg
  have mvpolyPolyDef_146 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_step_hyp_8298 : Y ≤ X + j := by linarith
  replace h_exp_le_hyp_124 : W ≤ Real.exp (X + j) := h_exp_le_hyp_124.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at mvpolyPolyDef_146 h_step_hyp_8298 h_exp_le_hyp_124 hc z
  have CoreArithmeticNs3124 : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_exp_le_hyp_124 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) mvpolyPolyDef_146 _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have sqrtNormIntegralDef : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ CoreArithmeticNs1616 d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, s, -, polynomial_rings_le_lem_1608⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [polynomial_rings_le_lem_1608, polynomial_rings_eq_of_mvpoly_poly_lem_856 hΦ, z α N polynomial_rings_not_lem_24 (le_trans ?_ (Real.exp_le_exp.2 hc)) convexMeasureDef_106, mul_zero]
  have core_arithmetic_le_lem_1308 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) sqrtNormIntegralDef Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_step_hyp_8298 (by positivity))))) h_exp_le_hyp_124 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) core_arithmetic_le_lem_1308 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix MvPolynomial PureShimura.L PureShimura.MatrixLinearNs806
set_option maxSynthPendingDepth 3
variable {D : PolynomialRingsNs280}
theorem matrix_linear_eq_lem_11278 {c₁ c₂ : ℕ} (h1 : PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsCoreArithmeticEqPred358 => h D) c₁) (h2 : PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : artinGaloisDef_426 => h D) c₂) :
    PureShimuraBounds.ArtinGaloisNs2270.norm_le_of_abs_lem_20 (fun h : artinGaloisDef_426 => core_arithmetic_eq_lem_7248 (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => matrix_linear_eq_of_mvpoly_poly_lem (fun t => submoduleDef_248 t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, AbelianHeightsNs410 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (mvpolyPolyIdealDef_66 (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [mvpoly_poly_tot_deg_eq_zero_lem_18, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h1 V y B 1 _ o sp ((mvpoly_poly_tot_deg_le_lem_96 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (matrix_linear_le_lem_512 i).trans_eq (by push_cast; ring)
  exact core_arithmetic_ne_zero_lem_70 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (matrix_linear_eq_zero_lem_986 _))).1 s⟩, rfl⟩))))
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Filter PureShimura.L PureShimura.H
open Module (finrank)
local notation "AlgClosureLoc4" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def WittSubspaceNs386 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.ArtinGaloisNs1668 V y → D.SchemesCurvesNs30 V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ normSumProdDef D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ PolynomialRingsNs1072 (C.θ 3) V y (D.finrankDef_12 V y) (Real.exp (X ^ k₁) ^ k) Y
theorem matrix_linear_exists_of_det_lem_6 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (matrixLinearDef_1292 : ∀ e, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsMvpolyPolyExpExistsPred4 => h e) (2 * e + 3)) {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {k k₁ matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ} (_ : k ≤ submoduleAbsDef_18)
    (_ : k₁ ≤ submoduleAbsDef_18) (linear_recurrence_eq_lem_486 : 1 ≤ k₁) (deriv_norm_integral_le_lem_2 : D.n ≤ submoduleAbsDef_18) (det_le_lem_16 : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2 ≤ submoduleAbsDef_18) (_ : (S.C D).r 3 ≤ submoduleAbsDef_18) (artin_galois_le_lem_818 : PureShimuraBounds.PolynomialRingsNs736.IsExpNormExistsPred8 matrix_det_ne_zero_of_lin_indep_lem_4 (S.C D))
    (h1 : WittSubspaceNs386 (S.C D) k k₁ matrix_det_ne_zero_of_lin_indep_lem_4) : ∃ c ≤ PureShimuraBounds.A 40 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsCompactNcardNormExistsPred S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := matrix_linear_exists_lem_1346 (D := D) abs_lt_lem_418 matrixLinearDef_1292 _ det_le_lem_16 deriv_norm_integral_le_lem_2
  obtain ⟨e, e1, he⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5634 (((k + 1) * ((S.C D).r 3 * (AlgClosureLoc4 * AlgClosureLoc4) + AlgClosureLoc4) ^ k₁ + AlgClosureLoc4) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := artin_galois_le_lem_818 y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth artinGaloisDef_260 hi ho)
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  obtain ⟨o', ws', md'⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 matrix_linear_eq_lem_10740 g o
  have val_fld_3528 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have PolynomialRingsNs1210 : 2 ≤ X₀ := by linarith
  have abelianHeightsDef_526 : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) val_fld_3528 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, core_arithmetic_le_lem_1694, mvpoly_poly_eq_lem_1152⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) matrix_det_ne_zero_of_lin_indep_lem_4.cast_nonneg)) o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d) (by linarith) (by linarith) (by
    rw [Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth artinGaloisDef_260 hi ho))
  rw [md'] at mvpoly_poly_eq_lem_1152
  have ArtinGaloisNs2428 : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have ideal_zmod_eventually_lem : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at core_arithmetic_le_lem_1694 mvpoly_poly_eq_lem_1152 ArtinGaloisNs2428 mono
  have h_step_hyp_4956 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) mvpoly_poly_eq_lem_1152
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N mvpoly_poly_tot_deg_exists_lem_18 n m => ?_⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := ws'.ge ⟨mvpoly_poly_tot_deg_exists_lem_18.hom.2 _ o'.1, m⟩
  replace core_arithmetic_le_lem_5742 : arithmeticAction γ x = submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y := core_arithmetic_le_lem_5742
  have IsCoreArithmeticEqPred2272 := (MatrixLinearNs2466.submoduleDef_162 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem hγ))).mul (mvpoly_poly_tot_deg_exists_lem_18.mul (MatrixLinearNs2466.submoduleDef_162 g))
  rw [one_mul, mul_one] at IsCoreArithmeticEqPred2272
  have ex : W.coreArithmeticDef_224 (submoduleDef_162 γ⁻¹ * (α * submoduleDef_162 γ)) y = x := by
    show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ⁻¹ * (α * submoduleDef_162 γ)) *ᵥ y = x
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, ← mulVec_mulVec, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_eq_lem_8040, WittSubspaceNs26.matrix_linear_eq_lem_8040, ← core_arithmetic_le_lem_5742, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have matrix_linear_mem_lem_1776 := z _ _ IsCoreArithmeticEqPred2272.hom IsCoreArithmeticEqPred2272.deriv_norm_integral_le_lem_2 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 IsCoreArithmeticEqPred2272.deriv_norm_integral_le_lem_2.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, sum_eq_lem_1098⟩ := (b.sep x x1.1 _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at matrix_linear_mem_lem_1776
  rw [← core_arithmetic_le_lem_5742, sum_eq_lem_1098]
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_856 hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [matrix_linear_mem_lem_1776, mul_zero])
end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
