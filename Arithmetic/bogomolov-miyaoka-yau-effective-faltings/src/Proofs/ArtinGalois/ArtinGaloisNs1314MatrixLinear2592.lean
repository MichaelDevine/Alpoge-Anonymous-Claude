import Proofs.ArtinGalois.ArtinGaloisNs1314CoreArithmeticNs14

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem matrix_linear_prop_lem_2592 (o : CoreArithmeticNs14) (h1 : IsArtinGaloisExistsPred438) (h2 : IsArtinGaloisLePred26) (h4 : IsArtinGaloisExistsPred238) (h5 : IsArtinGaloisEqPred1362) (core_arithmetic_eq_lem_23628 : IsArtinGaloisExistsPred62)
    (h_dvd_hyp_98 : MatrixLinearNs456) (h_eq_hyp_32 : ArtinGaloisNs732) (h_step_hyp_13094 : CoreArithmeticNs194) : IsWittSubspaceLePred48 := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have h_exp_le_hyp_114 := o.val_fld_3356 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.val_fld_154 L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.matrix_linear_eq_lem_3368 fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.complex_analytic_eq_lem_98, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, IsArtinGaloisPropPred142 p → p L Ω F t ρ r (E.complex_analytic_eq_lem_4 m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a h_eq_hyp_32
  exact ⟨_, _, h_step_hyp_13094 L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a core_arithmetic_eq_lem_23628).1, (a core_arithmetic_eq_lem_23628).2⟩, _, μ, 𝒱, a h_dvd_hyp_98 y hy, hμ⟩⟩

theorem core_arithmetic_eq_lem_224 (o : CoreArithmeticNs14) (it : IsArtinGaloisExistsPred288) (h3 : Uniform2) (h4 : IsPrimeSpectrumIdealNormIdealExistsPred50) (h_eq_hyp_32 : ArtinGaloisNs2320) (h_step_hyp_48100 : CoreArithmeticNs144) (hR : ArtinGaloisNs14)
    (h_step_hyp_13094 : CoreArithmeticNs202) (h12 : IsMatrixEqPred56) (h13 : CoreArithmeticNs2342) : IsCoreArithmeticEqZeroPred14 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.prime_val_lt_lem_2 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), CoreArithmeticValuesNs Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', MatrixLinearStruct40 L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have mvpolyPolySumDef_62 := o.k.artin_galois_eq_lem_4804 hB
  have hχ : (0 : ℝ) < 2 * genus Ω F - 2 := by
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genus Ω F - 2 with h_step_hyp_23934
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, h_step_hyp_47584, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.artin_galois_eq_lem_5900 hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.val_fld_3374 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have diff_on_diff_exists_lem_8 := o.val_fld_3662 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.prop_fld_1032
    exact ⟨c, fun v core_arithmetic_eq_lem_15176 => hc v ((hball b v).1 core_arithmetic_eq_lem_15176)⟩
  obtain ⟨-, hls, hl⟩ := o.IsLogPrimeEqPred L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', h_log_hyp_218, hst, IsPolyCoeffNatDegLePred6⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ diff_on_diff_exists_lem_8 (by positivity)
  have s1 : ConvexMeasureNs18 ((N ^ 2 / 3 : ℝ) • y) := mvpolyPolySumDef_62.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : ConvexMeasureNs18 ((-χ * N ^ 2 / 3) • IsLogPrimeEqPred ν E.Ξ) :=
    mvpolyPolySumDef_62.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := mvpolyPolySumDef_62.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := mvpolyPolySumDef_62.val_fld_2324.add _ _ s1 s2
  rw [mvpolyPolySumDef_62.val_fld_2324.smul _ _ hy, mvpolyPolySumDef_62.val_fld_2324.smul _ _ hls] at hm
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h_eq_hyp_32 L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩, core_arithmetic_iff_lem_736⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, core_arithmetic_iff_lem_736⟩
    have := hl b m m' (fun v core_arithmetic_eq_lem_15176 => p1 v ((hball b v).1 core_arithmetic_eq_lem_15176)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) core_arithmetic_ne_zero_lem_70
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * IsLogPrimeEqPred ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_eq_hyp_3604, P, G, G', Ψ, hS⟩ := h_step_hyp_48100 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v core_arithmetic_eq_lem_15176 => (hle b v).trans ((hball b v).2 core_arithmetic_eq_lem_15176)) hκ' h_log_hyp_218
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz h_eq_hyp_3604 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
  obtain ⟨r1, r2, matrix_linear_le_lem_238, -⟩ := hR K
  have val_fld_4070 : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one val_fld_4070]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → AbelianHeightsNs130 (q • convex_measure_eq_lem_120 K t) := fun q hq => matrix_linear_le_lem_238 q _ hq (r1 _ _)
  have witt_subspace_eq_lem_336 : AbelianHeightsNs130 (artinGaloisDef_1328 t K E + (E.k / 3 : ℚ) • convex_measure_eq_lem_120 K t) := by
    convert matrix_linear_le_lem_238 (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [artinGaloisDef_1328]
    module
  have core_arithmetic_exists_lem_182 : AbelianHeightsNs130 (cont_deriv_norm_eq_lem_4 K d - (1 / N : ℚ) • artinGaloisDef_34 t K E d + (artinGaloisDef_1328 t K E + (E.k / 3 : ℚ) • convex_measure_eq_lem_120 K t)) := by
    convert r2 _ _ (matrix_linear_le_lem_238 _ _ hN1 (r2 (cont_deriv_norm_eq_lem_4 K d) _ (r1 _ _) witt_subspace_eq_lem_336)) (matrix_linear_le_lem_238 (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [artinGaloisDef_34]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := h_step_hyp_13094 L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have sum_exists_of_lin_indep_lem := (h12 L Ω _ t _ hB hK B hI).1
  have log_le_fld_16 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * integrable_integral_eq_of_tendsto_lem y + -χ / 3 * integrable_integral_eq_of_tendsto_lem (IsLogPrimeEqPred ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.val_fld_2798, hU.artin_galois_prop_of_ideal_lem_22, hU.fL, hU.matrixDef_200, by simp [hU.IsArtinGaloisExistsPred252], ?_, by simp [hU.MatrixLinearNs1342], ?_⟩
    (sum_exists_of_lin_indep_lem _ (r2 _ _ core_arithmetic_exists_lem_182 (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.val_fld_246 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have matrix_linear_eq_lem_9940 := o.val_fld_1994 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at matrix_linear_eq_lem_8308
    linarith
  · convert sum_exists_of_lin_indep_lem _ (r2 _ _ (r2 (cont_deriv_norm_eq_lem_4 K d) _ (r1 _ _) witt_subspace_eq_lem_336) (q0 e (by positivity))) using 1
    module
  · have := hU.PolynomialRingsNs1028
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.MatrixLinearNs1342, hU.IsArtinGaloisExistsPred252]
  · have := hU.coreArithmeticDef_2528
    rw [hm] at this
    have e : B ((1 / N : ℚ) • artinGaloisDef_34 t K E d) ((1 / N : ℚ) • artinGaloisDef_34 t K E d) = B (artinGaloisDef_34 t K E d) (artinGaloisDef_34 t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem polynomial_rings_eq_lem_56 (artin_galois_exists_lem_512 : IsArtinGaloisEqPred1574) (artin_galois_eq_lem_9320 : IsArtinGaloisEqPred638) (artin_galois_eq_lem_5938 : IsMatrixLinearExistsPred340) (abs_eq_lem_252 : IsArtinGaloisEqPred1524)
    (artin_galois_eq_lem_2868 : ArtinGaloisNs1700) (artin_galois_eq_lem_2310 : IsArtinGaloisEqPred2182) (artin_galois_eq_lem_8126 : IsArtinGaloisEqPred2212) (artin_galois_eq_lem_882 : IsArtinGaloisEqPred1040)
    (artin_galois_eq_lem_1868 : IsArtinGaloisEqPred2096) (matrix_linear_eq_lem_3814 : IsArtinGaloisEqPred468) (artin_galois_eq_lem_6220 : IsArtinGaloisEqPred1028) (artin_galois_eq_lem_4336 : IsMatrixLinearEqPred1400)
    (artin_galois_eq_lem_2018 : IsMatrixLinearEqPred368) (artin_galois_subset_lem_60 : IsArtinGaloisEqPred438) (artin_galois_ne_zero_lem_468 : IsSchemesCurvesEqPred110) (matrix_linear_eq_lem_1484 : IsWittSubspaceEqPred1080) (MatrixLinearNs2210 : IsWittSubspaceEqPred1540)
    (artin_galois_eq_lem_2616 : CoreArithmeticNs2886) (artin_galois_eq_lem_10414 : IsMatrixLinearEqPred478) (artin_galois_eq_lem_2818 : IsCoreArithmeticEqPred2730) (artin_galois_eq_lem_8686 : IsArtinGaloisEqPred1388) (artin_galois_eq_lem_5906 : IsArtinGaloisEqPred1078)
    (submodule_eq_lem_374 : CoreArithmeticNs2392) (artin_galois_eq_lem_2726 : IsArtinGaloisEqPred354) (artin_galois_eq_lem_8866 : IsArtinGaloisEqPred1246) (artin_galois_eq_lem_9760 : WittSubspaceNs1142) :
    CoreArithmeticNs14 → IsArtinGaloisExistsPred288 → IsSubmoduleExistsPred50 → IsSumLePred102 → IsCoreArithmeticEqZeroPred14 := fun o it polynomial_rings_eq_lem_2330 polynomial_rings_eq_lem =>
  core_arithmetic_eq_lem_224 o it (artin_galois_eq_lem_2616 o (artin_galois_exists_lem_512 o) (matrix_linear_prop_lem_2592 o (artin_galois_eq_lem_9320 o) (artin_galois_eq_lem_5938 o) (artin_galois_eq_lem_2310 o (abs_eq_lem_252 o) (artin_galois_eq_lem_2868 o))
    (artin_galois_eq_lem_882 o) (artin_galois_eq_lem_1868 o (artin_galois_eq_lem_8126 o)) (matrix_linear_eq_lem_3814 o) (artin_galois_eq_lem_6220 o) (artin_galois_eq_lem_4336 o)) (artin_galois_eq_lem_2018 o))
    (artin_galois_eq_lem_10414 o (artin_galois_eq_lem_2018 o) (artin_galois_subset_lem_60 o) (artin_galois_ne_zero_lem_468 o) (matrix_linear_eq_lem_1484 o) (MatrixLinearNs2210 o)) (artin_galois_eq_lem_2818 o) (artin_galois_eq_lem_8686 o) artin_galois_eq_lem_5906
    (artin_galois_eq_lem_2726 o artin_galois_eq_lem_5906 submodule_eq_lem_374) (artin_galois_eq_lem_8866 o) (artin_galois_eq_lem_9760 o polynomial_rings_eq_lem_2330 polynomial_rings_eq_lem (artin_galois_eq_lem_8866 o))

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
