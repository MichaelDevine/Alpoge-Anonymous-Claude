import Proofs.CombinatoricsGraph.PolynomialRingsNs526CoreArithmeticMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 PolynomialRingsNs1846
open ArtinGaloisNs1350.CombinatoricsGraphNs618 (inj_eq_lem_352 polynomial_rings_eq_of_mvpoly_poly_lem_898 matrix_linear_eq_lem_8470)
theorem polynomial_rings_le_lem_2 (a1 : CombinatoricsGraphNs6) (mvpolyPolyDef_182 : IsArtinGaloisExistsPred218) (norm_integral_eq_of_measurable_lem : H.MatrixLinearNs2598) (mvpolyPolyDef_720 : MatrixLinearNs14.IsComplexAnalyticExistsPred80) : MatrixLinearNs2 := fun D C T o m is => by
  classical
  obtain ⟨ζ, h_step_hyp_52278, core_arithmetic_eq_lem_2488⟩ := is.core_arithmetic_eq_lem_2488
  obtain ⟨ζ', h_step_hyp_4614, norm_sum_eq_lem_28⟩ : ∃ ζ' : ℂ, IsAlgebraic ℚ ζ' ∧ ((∀ i, D.ArtinGaloisNs1316 3 T.k fun y => C.θ 3 y i) → ∀ σ x x' x'' u u'' α β, σ ζ' = ζ' →
      D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → C.SchemesCurvesNs244 σ x x' u → C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α x) x'' u'' → CoreArithmeticNs2200 u u'' α β → ∀ i j,
        σ (C.θ 3 (mvpoly_poly_eq_lem_4 α x) i / (D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ T.k * C.θ 3 x j)) = C.θ 3 (mvpoly_poly_eq_lem_4 β x') i / (D.detDef_26 (coeff_deg_sum_mem_lem β) x' ^ T.k * C.θ 3 x' j)) := by
    by_cases h : ∀ i, D.ArtinGaloisNs1316 3 T.k fun y => C.θ 3 y i
    · exact (norm_integral_eq_of_measurable_lem D C T.k h).imp fun _ p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨0, isAlgebraic_zero, fun p => (h p).elim⟩
  refine ⟨.adjoin ℚ {ζ, ζ', C.ζ 3}, IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl | rfl)
    exacts [h_step_hyp_52278.isIntegral, h_step_hyp_4614.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral]), fun s K ε W ψ l H N IsMatrixLinearExistsPred212 le => ?_⟩
  obtain ⟨-, den, pull, val, -, polynomial_rings_prop_lem_952, reg, -⟩ := a1 D C s K T o m ε W ψ l H N IsMatrixLinearExistsPred212
  have pl : ∀ {M γ}, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M → ∀ {y}, y ∈ D.X → ∀ a z, W.PolynomialRingsNs1928 y (W.π (matrixMatrixDef_106 γ.1) a) z ↔ W.PolynomialRingsNs1928 (arithmeticAction γ y) a z := fun g _ t a z =>
    core_arithmetic_eq_lem_4192 _ _ ▸ pull 1 _ (matrix_linear_mem_lem_924 g) _ t a z
  refine ⟨fun σ y y' u fx m₀ => ?_, fun M l a h => ?_⟩
  swap
  · obtain ⟨A, hA⟩ := combinatorics_graph_eq_of_matrix_sum_lem IsMatrixLinearExistsPred212 mvpolyPolyDef_720 l h
    refine ⟨insert ⟨ζ, mem_algebraicClosure_iff.2 h_step_hyp_52278⟩ (insert ⟨C.ζ M, mem_algebraicClosure_iff.2 (C.base M l.1 l.2).2⟩ A), fun σ f => ?_⟩
    have matrix_linear_ne_zero_lem_38 : σ (C.ζ M) = C.ζ M := f _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨y', u, m₀, c⟩ := (C.ex M σ l.1 l.2 matrix_linear_ne_zero_lem_38).1 _ (mem_connectedComponentIn D.mem)
    obtain ⟨Φ, matrix_linear_le_lem_2338, -, mv⟩ := core_arithmetic_eq_lem_2488 σ _ _ u (f _ (Finset.mem_insert_self _ _)) m₀ (C.wf _ _ _ _ m₀).2.2.1
    obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) matrix_linear_le_lem_2338.2.1
    have := val_lt_lem_128 IsMatrixLinearExistsPred212 m₀ matrix_linear_le_lem_2338.2.1 mv hΨ l h
    rw [hA (fun c p => f c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem p))) matrix_linear_ne_zero_lem_38 m₀ c matrix_linear_le_lem_2338.2.1 mv hΨ] at this
    exact ⟨⟨_, _, _, m₀, c⟩, fun x x' v z mk c' => this x x' v z mk (core_arithmetic_dvd_lem_168 c' (matrix_eq_lem_450 c))⟩
  have abelianHeightsDef_16 : ∀ c ∈ ({ζ, ζ', C.ζ 3} : Set ℂ), σ c = c := fun c p => fx c (le (IntermediateField.subset_adjoin _ _ p))
  obtain ⟨Φ, matrix_linear_le_lem_2338, schemesCurvesDef_654, mv⟩ := core_arithmetic_eq_lem_2488 σ _ _ u (abelianHeightsDef_16 _ (.inl rfl)) m₀ (C.wf _ _ _ _ m₀).2.2.1
  obtain ⟨Ψ, hΨ⟩ := lift (W := W) (ψ := ψ) matrix_linear_le_lem_2338.2.1
  have artin_galois_prop_lem_84 : ∀ {M a}, ConvexMeasureNs412 M → a ∈ W.ConvexMeasureSitesNs M → W.CoreArithmeticNs3204 σ M (u M) a (Ψ a) := val_lt_lem_128 IsMatrixLinearExistsPred212 m₀ matrix_linear_le_lem_2338.2.1 mv hΨ
  have matrix_det_eq_lem_252 : ∀ (a b : W.F) (S : Finset W.F) (L : ℕ), 0 < L → (∀ x x' v, (∀ c ∈ S, ∃ z, W.PolynomialRingsNs1928 x c z) → C.SchemesCurvesNs244 σ x x' v →
      MatrixLinearNs774 L (v L) (u L) → ∃ z, W.PolynomialRingsNs1928 x' (Ψ a) z ∧ W.PolynomialRingsNs1928 x' b z) → Ψ a = b := fun a b S L p h => by
    obtain ⟨M, l, q⟩ := polynomial_rings_prop_lem_952 (a - Ψ.symm b)
    obtain ⟨x, t, e⟩ := den (insert (a - Ψ.symm b) S)
    obtain ⟨z, e1, e2⟩ := e _ (Finset.mem_insert_self _ _)
    have p' := mul_pos p l.1
    obtain ⟨x', v, mk, c⟩ := core_arithmetic_exists_lem_286 m₀ p' (l.2.mul_left L) t
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := h x x' v (fun c p => (e c (Finset.mem_insert_of_mem p)).imp fun _ p => p.1) mk
      (ideal_prime_eq_zero_lem mk m₀ p' (dvd_mul_right _ _) c)
    have := artin_galois_prop_lem_84 l q x x' v z mk (ideal_prime_eq_zero_lem mk m₀ p' (dvd_mul_left _ _) c) e1
    rw [map_sub, Ψ.apply_symm_apply] at this
    rw [sub_eq_zero.1 (e2 ((map_eq_zero σ).1 ((combinatorics_graph_eq_lem_3368 this (core_arithmetic_eq_lem_15990 abelianHeightsDef_260 complexAnalyticDef_38)).trans (sub_self w)))), Ψ.apply_symm_apply]
  have matrixDef_896 : ∀ l, T.φ (ψ (W.ζ 1 l)) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := IsMatrixLinearExistsPred212.matrixDef_896 1 l
    rw [map_one, inv_one, map_one] at this
    exact eq_div_of_mul_eq ((map_ne_zero_iff _ inj_eq_lem_352).2 T.val_fld_3136.1) this
  refine ⟨Ψ, fun c c' e => ψ.injective (T.φ.injective ?_), fun i l => ψ.injective (T.φ.injective ?_), fun M l a =>
    ⟨⟨fun h => schemes_curves_iff_lem_6.2 fun γ g => ?_, fun h => schemes_curves_iff_lem_6.2 fun γ g => (matrix_det_eq_lem_252 a _ {a} M l.1 fun x x' v e mk c => ?_).symm⟩, artin_galois_prop_lem_84 l⟩,
    fun d α β x₁ x₁' u₁ h h' m₁ l₁ i l => ?_⟩
  · rw [hΨ, IsMatrixLinearExistsPred212.cs, IsMatrixLinearExistsPred212.cs, matrix_linear_eq_lem_8470]
    exact congrArg _ (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => (matrix_linear_le_lem_2338.1 c x).trans (e.symm.trans (AlgHom.commutes (T.ev x) c').symm))
  · rw [hΨ, ArtinGaloisNs530.f, map_div₀, map_div₀, matrixDef_896, matrixDef_896, div_div_div_cancel_right₀ ((map_ne_zero_iff _ inj_eq_lem_352).2 T.val_fld_3136.1), map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, schemesCurvesDef_654, schemesCurvesDef_654]
  · obtain ⟨M₁, l₁, q⟩ := polynomial_rings_prop_lem_952 a
    obtain ⟨x, t, e⟩ := den {a, W.π (matrixMatrixDef_106 γ.1) a, W.π (matrixMatrixDef_106 γ.1) a - a}
    obtain ⟨z₁, e1, -⟩ := e a (by simp)
    obtain ⟨z₂, e2, -⟩ := e (W.π (matrixMatrixDef_106 γ.1) a) (by simp)
    obtain ⟨z, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := e (W.π (matrixMatrixDef_106 γ.1) a - a) (by simp)
    have p := mul_pos l.1 l₁.1
    obtain ⟨x', v, mk, c⟩ := core_arithmetic_exists_lem_286 m₀ p (l.2.mul_right M₁) t
    obtain ⟨x'', v', mk', c'⟩ := core_arithmetic_exists_lem_286 m₀ p (l.2.mul_right M₁) (polynomial_rings_mem_lem_578 g t)
    obtain ⟨δ, d3, rfl, h_le_hyp_6906⟩ := core_arithmetic_exists_lem_518 mk (core_arithmetic_exists_lem_1150 mk' (core_arithmetic_le_lem_6248 l.2 g) t)
    have convexMeasureDef_96 : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 d3).1, matrix_norm_iff_of_prime_lem.2 (core_arithmetic_eq_of_zmod_lem_148 mk l.1 (by
      rw [← map_mul, ← matrix_norm_iff_of_prime_lem.1 (h_le_hyp_6906 M l.1), map_mul, matrix_norm_iff_of_prime_lem.1 (core_arithmetic_iff_lem_334.1 g).2, map_one, mul_one, one_mul,
        matrix_norm_iff_of_prime_lem.1 (ideal_prime_eq_zero_lem mk' mk p (dvd_mul_right _ _) (core_arithmetic_dvd_lem_168 c' (matrix_eq_lem_450 c)))]))⟩
    have k := (pl convexMeasureDef_96 (C.wf _ _ _ _ mk).2.1 _ _).2 (artin_galois_prop_lem_84 l₁ q _ _ v' z₂ mk' (ideal_prime_eq_zero_lem mk' m₀ p (dvd_mul_left _ _) c') ((pl g t _ _).1 e2))
    rw [schemes_curves_iff_lem_6.1 h δ convexMeasureDef_96] at k
    exact sub_eq_zero.1 (matrix_linear_eq_lem_662 ((combinatorics_graph_eq_lem_3368 matrix_linear_eq_lem_9940 (core_arithmetic_eq_lem_15990 e2 e1)).trans (sub_eq_zero.2 (σ.injective
      (combinatorics_graph_eq_lem_3368 k (artin_galois_prop_lem_84 l₁ q _ _ v z₁ mk (ideal_prime_eq_zero_lem mk m₀ p (dvd_mul_left _ _) c) e1))))))
  · obtain ⟨z, e⟩ := e a (Finset.mem_singleton_self a)
    exact ⟨σ z, artin_galois_prop_lem_84 l h _ _ v z mk c e, (pl g (C.wf _ _ _ _ mk).2.1 _ _).2 (artin_galois_prop_lem_84 l h _ _ _ z (core_arithmetic_mem_lem_16 mk (core_arithmetic_le_lem_6248 l.2 g))
      (one_mul (u M) ▸ artin_galois_prop_lem_720 (core_arithmetic_iff_lem_334.1 g).2 c) e)⟩
  · obtain z0 | z0 := eq_or_ne (W.ζ 1 i) 0
    · rw [z0, div_zero, div_zero, map_zero]
    obtain ⟨M, MvpolyPolyCardStruct14, q⟩ := polynomial_rings_prop_lem_952 (W.ζ α l / W.ζ 1 i)
    have p := mul_pos three_pos (pow_pos h.1 2)
    refine matrix_det_eq_lem_252 _ _ (Finset.univ.image (W.f i)) (M * (3 * d ^ 2)) (mul_pos MvpolyPolyCardStruct14.1 p) fun x x' v e mk c => ?_
    obtain ⟨t, t', matrix_linear_eq_lem_12938, -⟩ := C.wf _ _ _ _ mk
    have core_arithmetic_exists_lem_50 : C.θ 3 x i ≠ 0 := fun z => by
      obtain ⟨I, n, -⟩ := m.core_arithmetic_eq_lem_19028 (o.sec x)
      obtain ⟨a, ha⟩ := IsMatrixLinearExistsPred212.is.2.1.2
      rw [map_mul, ha x t] at n
      have n' := right_ne_zero_of_mul (left_ne_zero_of_mul n)
      obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (((val 1 1 complex_analytic_ne_zero_lem_18 _ i).2 x t).2 n').2
      obtain ⟨w, -, abelianHeightsDef_260, -⟩ := e (W.f i (ε (I 0))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have := map_mul (W.ev x) ⟨_, abelianHeightsDef_260⟩ ⟨_, mvpoly_poly_eq_lem_1986⟩
      rw [polynomial_rings_eq_lem_4406, z, zero_div, mul_zero, show (⟨_, abelianHeightsDef_260⟩ * ⟨_, mvpoly_poly_eq_lem_1986⟩ : W.L x) = 1 from Subtype.ext (show W.f _ _ * W.f _ _ = 1 by
        rw [ArtinGaloisNs530.f, ArtinGaloisNs530.f, div_mul_div_cancel₀ z0, div_self ((reg x t _).1 n').1]), map_one] at this
      exact one_ne_zero this
    obtain ⟨-, -, ρ, IsCoreArithmeticExistsPred468, hρ⟩ := (C.ex 3 σ three_pos dvd_rfl (abelianHeightsDef_16 _ (.inr (.inr rfl)))).2 _ _ _ mk matrix_linear_eq_lem_12938
    have h_le_hyp_7984 : C.θ 3 x' i ≠ 0 := by
      rw [hρ]
      exact mul_ne_zero IsCoreArithmeticExistsPred468 ((map_ne_zero σ).2 core_arithmetic_exists_lem_50)
    obtain ⟨A, a⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
    obtain ⟨B, b⟩ := (complex_analytic_iff_lem_66.1 h').2.2.2.2.1
    obtain ⟨w, submodule_eq_lem_196, lw, -⟩ := (mvpolyPolyDef_182 D C σ d α x x' v h mk).2.2 β A B (u₁ (3 * d ^ 2)) 3 h' a b ⟨three_pos, dvd_rfl⟩
      (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (core_arithmetic_eq_lem_17568 m₁ p (dvd_mul_right _ _))) (C.wf _ _ _ _ m₁).2.2.1) (matrix_norm_iff_of_prime_lem.2 (by
        rw [map_mul, map_mul, core_arithmetic_eq_lem_15250 m₀ m₁ l₁ a b _ p, matrix_norm_iff_of_prime_lem.1 (ideal_prime_eq_zero_lem mk m₀ (mul_pos MvpolyPolyCardStruct14.1 p) (dvd_mul_left _ _) c)]))
    refine ⟨_, artin_galois_prop_lem_84 MvpolyPolyCardStruct14 q _ _ v _ mk (ideal_prime_eq_zero_lem mk m₀ (mul_pos MvpolyPolyCardStruct14.1 p) (dvd_mul_right _ _) c) (((val d α h i l).2 x t).2 core_arithmetic_exists_lem_50).1, ?_⟩
    rw [IsMatrixLinearExistsPred212.is.2.2, norm_sum_eq_lem_28 (fun i => mul_one T.k ▸ (IsMatrixLinearExistsPred212.is.2.1.1.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X _ _, fun _ _ =>
      (MvPolynomial.eval_X _).symm⟩) σ x x' _ v w α β (abelianHeightsDef_16 _ (.inr (.inl rfl))) (prime_spectrum_ideal_norm_ideal_le_lem_2 h) (prime_spectrum_ideal_norm_ideal_le_lem_2 h') mk submodule_eq_lem_196 lw, ← IsMatrixLinearExistsPred212.is.2.2]
    exact (((val d β h' i l).2 x' t').2 h_le_hyp_7984).1
end PureShimura.PolynomialRingsNs526
