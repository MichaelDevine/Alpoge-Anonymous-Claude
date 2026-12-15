import Proofs.PolynomialRings.ArtinGaloisNs78CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding MatrixLinearNs1568
open MatrixLinearNs2372 (ArtinGaloisNs1088 MatrixLinearNs1568 artinGaloisDef_1040 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ConvexMeasureCellNs8 IsCoreArithmeticIffPred24)
open OptimalSubvarieties (co absDef_574 matrixLinearDef_1370 tau_2 tensorLiouvilleDef_74 complexAnalyticDef_96)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem computable_eq_lem_10 (a : CoreArithmeticStruct268) (go : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (mu : IsCardMemPred4) : IsPolynomialRingsExistsPred64 := fun g M r R lv scheme_eq_lem_284 => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.polynomial_rings_prop_lem_952
  have H : OptimalSubvarieties.PolynomialRingsNs58.MatrixLinearNs44 := ⟨a.G.f.val_fld_4024, a.G.f.val_fld_3636, a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166⟩
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M _ _ G.good
  have c0 := fun (T : ArtinGaloisNs1088 (g + r)) t => OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_eq_lem_7618 (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  have h_le_hyp_9428 : ContainsSpecialLinear R := lv.absProdDef_2.mono m
  have g1 : g ≤ R := le_self_add.trans scheme_eq_lem_284.2
  have r1 : r ≤ R := le_add_self.trans scheme_eq_lem_284.2
  have M0 := lv.1
  have d0 : ∀ T ∈ absDef_574 g r, 0 < detDef_12 T := fun T t => t.2.2.det_pos
  refine ⟨_, matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (card_ne_zero_lem_14 g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨tensorLiouvilleDef_126, p⟩ := (coreArithmeticDef_2492.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 tensorLiouvilleDef_126
    have k : ∀ T ∈ absDef_574 g r, ∀ s : ℂ, co M (MatrixLinearNs2372.arithmeticAction β.1 T) = s • co M T → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction γ₀.1 (tau_2 T)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) :=
      fun T t s hs => funext fun x => by rw [← H.matrix_eq_lem_1976 d t, ← c0 _ (H.mvpoly_poly_val_exists_lem_10 tensorLiouvilleDef_126 t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨tensorLiouvilleDef_126, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.abelian_heights_eq_lem_2914 g r).2.2.1 β tensorLiouvilleDef_126, H.matrix_linear_exists_lem_938 d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.convex_measure_mem_lem_12 hτ 0 isSymm_zero)
    have := k _ (H.convex_measure_mem_lem_12 hτ 0 isSymm_zero) s y
    rw [H.matrix_linear_mem_lem_1160 hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := core_arithmetic_le_lem_104 l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := coreArithmeticDef_2492.off T₁ t₁
    choose c hc using w
    have matrixLinearDef_1292 := OptimalSubvarieties.B.CoreArithmeticNs104.artin_galois_le_lem_1146 (r := r) ⟨a.G.f.val_fld_4024, a.G.f.val_fld_3636, a.G.f.val_fld_578, a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166, a.b.val_fld_3134, a.b.hB1,
      a.b.val_fld_5592⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨MatrixLinearNs996, WittSubspaceWeightNs10⟩ := polynomial_rings_ne_zero_lem_18 g1 scheme_eq_lem_284.1
    generalize OptimalSubvarieties.ComplexAnalyticNs34.mvpoly_poly_eq_zero_of_prime_val_lem g (E 95 M) = N at matrixLinearDef_1292 MatrixLinearNs996 WittSubspaceWeightNs10
    refine ⟨(4 ^ g + Fintype.card (complexAnalyticDef_96 r)) * N, matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.mul (.add (.pow .abelian_heights_le_lem_14 (.coreArithmeticDef_56 g1)) (.core_arithmetic_le_lem_78 (b := r * r + 1) ?_
      (.add (.mul (.coreArithmeticDef_56 r1) (.coreArithmeticDef_56 r1)) .abelian_heights_le_lem_14))) WittSubspaceWeightNs10.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : tensorLiouvilleDef_74 g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : tensorLiouvilleDef_74 g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace matrixLinearDef_1292 := fun Y y k k' => matrixLinearDef_1292 T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow MatrixLinearNs996, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have WittSubspaceNs1172 := prod_le_lem_78 Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (matrixLinearDef_1292 _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (prod_le_lem_78 _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := coreArithmeticDef_2492.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.pow .abelian_heights_le_lem_14 (.coreArithmeticDef_56 g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := core_arithmetic_eq_zero_lem_48 l hU k
    choose C C0 hC using fun x => (OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_eq_lem_2390 H a.b.hB1 G.good coreArithmeticDef_2492 x).IsMvpolyPolyCardExistsPred10
    obtain ⟨K', linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(OptimalSubvarieties.PolynomialRingsNs58.core_arithmetic_le_lem_90 x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(OptimalSubvarieties.PolynomialRingsNs58.core_arithmetic_le_lem_90 x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (OptimalSubvarieties.PolynomialRingsNs58.exp_norm_abs_le_lem_46 _ _ b) (C0 x)).trans (linear_recurrence_eq_lem_486 x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end MixedShimuraBounds.ArtinGaloisNs78
