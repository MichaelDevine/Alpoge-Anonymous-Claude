import Proofs.CoreArithmetic.MatrixLinearNs2236SubmoduleMatrixCard
import Proofs.MatrixLinear.PolynomialRingsNs1072MatrixLinearExists
import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs2236
open PureShimura ArtinGaloisNs2270 Matrix Metric PolynomialRingsNs606 PolynomialRingsNs606.PolynomialRingsNs1072
local notation "AlgClosureLoc4" => (Polynomial.X : Polynomial ℕ)

theorem core_arithmetic_prop_lem_550 {R a k c₁ c₂ : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (st : IsMvpolyPolyCardExistsPred10 (fun _ : True => core_arithmetic_exists_lem_302 c) k)
    (matrix_linear_eq_lem_2250 : norm_le_of_abs_lem_20 (fun h : artinGaloisDef_426 => core_arithmetic_eq_lem_7248 (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : IsAbsLePred116 D R) (combinatorics_graph_eq_lem_5482 : PolynomialRingsNs736.IsAnalyticDetDerivExistsPred2 a R C)
    (IsCoreArithmeticLtPred24 : IsArtinGaloisEqPred1018 ℂ a c.B) (sumDef_200 : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ WittSubspaceNs386 C k k₁ R := by
  have : R ≤ R := le_rfl
  have MatrixLinearNs1918 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) abs_lt_lem_418)
  obtain ⟨e, e1, he⟩ := core_arithmetic_le_lem_5634 (((AlgClosureLoc4 * (R * (1 + R * (1 + AlgClosureLoc4))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (AlgClosureLoc4 * (R * (1 + R * (1 + AlgClosureLoc4))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + AlgClosureLoc4)) + R * (AlgClosureLoc4 + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, ArtinGaloisNs2270.ad abs_lt_lem_418 (e1.trans (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)), e.succ_pos, fun y V B X witt_subspace_eq_lem_2272 o d PolynomialRingsNs1210 IsFinrankSubmoduleExistsPred4 dp => ?_⟩
  replace he := (he X PolynomialRingsNs1210).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((core_arithmetic_le_lem_6338 D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg PolynomialRingsNs736.norm_le_lem_444.le)).le.trans (by
      unfold PolynomialRingsNs736.mvpoly_poly_coeff_ne_zero_lem; gcongr)⟩
  obtain ⟨n, t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := matrix_linear_eq_lem_2250 V y K o (submodule_matrix_abs_exists_lem_2 o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have witt_subspace_le_lem_560 : 0 ≤ R * (X + R) := mul_nonneg MatrixLinearNs1918.le (by linarith)
  have core_arithmetic_eq_lem_5898 := norm_nonneg y
  have val_mem_lem_44 : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_eq_hyp_2210 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_eq_hyp_860 := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 fun g mvpoly_poly_tot_deg_exists_lem_18 hg => ?_⟩
  obtain ⟨i₀, I, -, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := combinatorics_graph_eq_lem_5482 c IsCoreArithmeticLtPred24 _ ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, sumDef_200⟩ g _ mvpoly_poly_tot_deg_exists_lem_18 rfl
  have r : (Real.exp Z)⁻¹ ≤ (PolynomialRingsNs736.core_arithmetic_exists_lem_920 C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp MatrixLinearNs1918 (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, witt_subspace_eq_lem_336.mono (ball_subset_ball r), fun v m => (core_arithmetic_exists_lem_182 v (ball_subset_ball r m)).2, r.trans matrix_linear_ne_zero_lem_334⟩

theorem core_arithmetic_le_lem_5684 {D : PolynomialRingsNs280} {R : ℕ} (s : ArtinGaloisNs818 D R) : ArtinGaloisNs2270.MatrixLinearNs466 D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem core_arithmetic_prop_lem_3516 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (fr : PolynomialRingsNs78.ConvexMeasureStruct12) (el : PolynomialRingsNs78.artinGaloisDef_426) (ke : PolynomialRingsNs78.IsFinrankLePred12) (pi : PolynomialRingsNs78.IsCoreArithmeticEqPred358) (sum_eq_lem_1098 : IsCoreArithmeticExistsPred96)
    {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F)
    (nm : ExplicitInequalities F S) (cn : PolynomialRingsNs736.IsDiffAbsExistsPred F) (ch : PolynomialRingsNs736.IsDiffExistsPred10 F) (sum_eq_lem_636 : PolynomialRingsNs736.IsAbsNeZeroPred26 F) (p0 : coreArithmeticDef_1406 F) (artin_galois_le_lem_818 : PolynomialRingsNs736.IsExpNormAbsExistsPred2 F S) (combinatorics_graph_eq_lem_5482 : PolynomialRingsNs736.complexAnalyticDef_108 F S) :
    coreArithmeticDef_1404 S (IsCombinatoricsGraphLePred60 F) := fun D R b s l => by
  have abs_lt_lem_418 := s.1
  have deriv_norm_integral_le_lem_2 := s.2.1.1
  have s' := PolynomialRingsNs736.core_arithmetic_le_lem_846 g s
  obtain ⟨c, IsCoreArithmeticLtPred24, -⟩ := (PolynomialRingsNs736.ComplexAnalyticNs36.at ch g s 0 1).1
  obtain ⟨k, linear_recurrence_eq_lem_486, st⟩ := matrix_linear_exists_of_norm_abs_lem (s' 9).1 c (s' 9).2.1.1 ((IsSubmoduleMatrixCardExistsPred c).trans (s' 9).2.1.1) (core_arithmetic_eq_lem_6362 (s' 1) c IsCoreArithmeticLtPred24 (PolynomialRingsNs736.artin_galois_le_lem_1066 g R))
    (PolynomialRingsNs736.ComplexAnalyticNs36.at cn g s 0 9).2 fun i j => (K.CoreArithmeticNs186.norm_le_lem_130 _ _ (IsCoreArithmeticLtPred24 (i, j, ()))).1.trans (by
      exact_mod_cast (ArtinGaloisNs2270.ad (s' 1).1 (j := 0) le_rfl (IsAbelianHeightsLePred24 (s' 1).1 (by decide))).trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (core_arithmetic_le_lem_5684 (s' 2)) (PolynomialRingsNs736.ComplexAnalyticNs36.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (core_arithmetic_le_lem_5684 (s' 2)) ((sum_eq_lem_1098 _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply mu abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) (g.le R))).imp
    fun _ h => ⟨h.1.trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R), h.2⟩)
  obtain ⟨k₁, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, nd⟩ := core_arithmetic_prop_lem_550 (s' 9).1 core_arithmetic_le_lem_6338 c st (matrix_linear_eq_lem_11278 h1 h2) (a1.trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R)) (a2.trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R))
    (PolynomialRingsNs736.ComplexAnalyticNs36.at (core_arithmetic_eq_lem_25168 g sum_eq_lem_636) g s 0 9) (PolynomialRingsNs736.ComplexAnalyticNs36.at combinatorics_graph_eq_lem_5482 g s 1 9) IsCoreArithmeticLtPred24 (PolynomialRingsNs736.ComplexAnalyticNs36.at sum_eq_lem_636 g s 0 1).2.1
  exact (matrix_linear_exists_of_det_lem_6 (s' 13).1 artinGaloisDef_260 (fun e => (fr e).2.1) (linear_recurrence_eq_lem_486.trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R)) (linear_recurrence_eq_lem_500.trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R)) linear_recurrence_eq_lem_320 (s' 13).2.1.1
    ((tensorPower abs_lt_lem_418 (det_le_lem_40 abs_lt_lem_418 (core_arithmetic_le_lem_5684 s)) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))).trans (PolynomialRingsNs736.artin_galois_le_lem_1066 g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) abs_lt_lem_418⟩).r.trans (J.abs_le_of_mono_lem_12 g (a := 1) (by decide) R)) (PolynomialRingsNs736.ComplexAnalyticNs36.at artin_galois_le_lem_818 g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((PolynomialRingsNs736.artin_galois_le_lem_1066 g R (k := 18)).trans (PolynomialRingsNs736.artin_galois_le_lem_1132 g l)), h.2⟩
end PureShimuraBounds.MatrixLinearNs2236
