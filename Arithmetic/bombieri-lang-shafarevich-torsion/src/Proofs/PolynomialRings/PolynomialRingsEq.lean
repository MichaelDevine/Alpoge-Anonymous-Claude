import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2622FinrankExistsCard
import Proofs.PolynomialRings.PolynomialRingsNs500SubmoduleAbsMem
import Proofs.MatrixLinear.CoreArithmeticNs2522CoeffNatDeg
import Proofs.CoreArithmetic.CoreArithmeticNs2522DetNeZero
import Proofs.ComplexAnalytic.KAnalyticEqDiff
import Proofs.WittSubspace.TWittSubspace234
set_option autoImplicit false

open MvPolynomial CoreArithmeticNs1168.K CoreArithmeticNs2522 CoreArithmeticNs2522.MatrixLinearNs122 CanonicalHeights.P.PolynomialRingsNs500 in
theorem CanonicalHeights.P.polynomial_rings_eq_lem_4452 : CanonicalHeights.IsAbelianHeightsEqPred502 := by
  intro g e W c ε θ finrankDef_12 T _ x τ ρ P y sumDef_200 H
  have sg := finrankDef_12.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, idealDef_134⟩ := SchemesCurvesNs286.T.witt_subspace_iff_lem_84 sg
  obtain ⟨π, hπ⟩ := sg.polynomial_rings_prop_lem_1754
  have coreArithmeticDef_584 : ∀ v, core_arithmetic_nonempty_lem 4 W (((4 : ℕ) : ℝ) • v) = suppCoeffDef 4 W v := fun v => _root_.funext (witt_subspace_ne_zero_lem_248 sg _)
  have normDef_18 : ∀ v, suppCoeffDef 4 W v ≠ 0 := fun v => coreArithmeticDef_584 v ▸ abs_ne_zero_lem_314 sg ev four_ne_zero _
  have abelianHeightsDef_526 : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ suppCoeffDef 4 W v = s • abelianHeightsDef_556 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.complex_analytic_eq_lem_190 4 v).symm.trans_ne (normDef_18 v)), (sg.complex_analytic_eq_lem_190 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ core_arithmetic_nonempty_lem 4 W a = s • abelianHeightsDef_556 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := abelianHeightsDef_526 v
    exact ⟨_, s, a, (coreArithmeticDef_584 v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ core_arithmetic_nonempty_lem 4 W a = s • abelianHeightsDef_556 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := abelianHeightsDef_526 (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← coreArithmeticDef_584, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : MvpolyPolyDerivStruct18 (core_arithmetic_nonempty_lem 4 W) := abelian_heights_eq_lem_124 sg ev id
  obtain ⟨F, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrixLinearDef_1116 idealDef_134.diff idealDef_134.ne idealDef_134.core_arithmetic_eq_lem_19028 r1 r2
  obtain ⟨f, free⟩ := mvpoly_poly_eq_zero_lem_158 F cp linear_recurrence_eq_lem_486 fun a => det_ne_zero_of_lin_indep_matrix_lem_2 (linear_recurrence_eq_lem_500 a)
  have dep : ∀ L : (MatrixLinearNs1568 (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (wittSubspaceDef_174 g 4) ∧ ∀ a, eval (L (core_arithmetic_nonempty_lem 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, AbelianHeightsNs520 4 W 1 fun a => L (core_arithmetic_nonempty_lem 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 L k
      simp only [b]
      exact AbelianHeightsNs520.eval (w := 1) (witt_subspace_eq_lem_2652 sg ev) a
    exact mvpoly_poly_ne_zero_lem_94 (fun a => L (core_arithmetic_nonempty_lem 4 W a)) h1 h2 fun i =>
      card_le_of_mvpoly_poly_lem_20 g (AbelianHeightsNs520.card_le_of_matrix_lem_2 sg ev four_ne_zero (by positivity) (fun u => AbelianHeightsNs520.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => sumDef_200 (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := idealDef_134.submodule_mem_lem_6 n0 fun R d hR matrix_det_eq_lem_252 => by_contra fun n => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_prop_of_mvpoly_poly_lem_458 (p := core_arithmetic_nonempty_lem 4 W) 0 (prime_eventually_lem fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (abelianHeightsDef_556 4 W z) R = 0 := matrix_det_eq_lem_252 z
      rw [q, submodule_abs_mem_lem_20 hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := sum_prod_eq_of_mvpoly_poly_lem_2 _ Q witt_subspace_eq_lem_336
    refine matrix_linear_ne_zero_lem_334 ?_
    rw [hr, CanonicalHeights.P.PolynomialRingsNs500.sum_iff_lem_44]
    refine artin_galois_exists_lem_598 e r (fun t => CanonicalHeights.prod_eq_lem_2 _ (x t)) (CanonicalHeights.prod_eq_lem_2 _ y) H fun t => ?_
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v core_arithmetic_eq_lem_15176.symm
    have u := core_arithmetic_exists_lem_182 (((4 : ℕ) : ℝ) • v)
    rw [coreArithmeticDef_584, hs, submodule_abs_mem_lem_20 witt_subspace_eq_lem_336] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (normDef_18 v))))
    rw [hr, CanonicalHeights.P.PolynomialRingsNs500.sum_iff_lem_44] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := abelianHeightsDef_526 v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : suppCoeffDef 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, CanonicalHeights.P.CoreArithmeticNs2622.finrank_exists_of_card_abs_lem e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (normDef_18 v))) (congrFun (q.symm.trans hb))⟩
