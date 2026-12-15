import Proofs.CoreArithmetic.CoreArithmeticUnitPart37
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves368
import Proofs.ArtinGalois.ArtinGaloisNs896PrimeSpectrumIdeal

namespace CoreArithmeticNs2522

open NumberField SchemesCurvesGaloisNs4 in
theorem ideal_eq_lem_302 {K L : AlgClosureLoc10} [NumberField K] [NumberField L] [Algebra K L]
    (hKL : ∀ x : K, (algebraMap K L x : AlgebraicNumbers) = x) (v : ArtinGaloisNs2550 L)
    (h : ∀ g, IsCoreArithmeticLePred428 (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := SchemesCurvesNs36.core_arithmetic_eq_lem_4310 v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := ArtinGaloisNs790.ArtinGaloisNs2322.artin_galois_eq_lem_9026 K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, SchemesCurvesNs36.ArtinGaloisNs896.val_le_lem_2 E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module NumberField Arithmetic2.AbelianHeights ArtinGaloisNs2628

theorem artin_galois_eq_zero_of_finrank_lem {K : AlgClosureLoc10} [NumberField K] (B : SchemesCurvesNs602 K) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ (N ^ (2 * SchemesCurvesNs36.dim B)).factorial * (finrank ℚ K * N) ∧
      (∀ z, z ^ N = 1 → z ∈ L) ∧ ∀ γ : CoreArithmeticNs92 K, (∀ z ∈ L, γ.1 z = z) ↔
        (∀ z, z ^ N = 1 → γ.1 z = z) ∧ ∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 B, N • P = 0 → γ • P = P := by
  have := NeZero.mk N₀
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers N
  obtain ⟨K₁, _, le₁, mem, logDef_28, h_step_hyp_52016⟩ := artin_galois_mem_of_finrank_lem (K := K) N₀ hζ.1
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 B N₀
  obtain ⟨L, _, le₂, logDef_44, h_step_hyp_42250⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 B)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin (PolynomialRingsNs410.sumDef_10 _ B _ N₀).2.le
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  have root (z) (h : z ^ N = 1) : z ∈ L := (hζ.eq_pow_of_pow_eq_one h).elim fun i q => q.2 ▸ le₂ (pow_mem mem i)
  exact ⟨L, ‹_›, le₁.trans le₂, logDef_44.trans (Nat.mul_le_mul_left _ logDef_28), root, fun γ =>
    ⟨fun h => ⟨fun z q => h z (root z q), (h_step_hyp_42250 ⟨γ.1, fun z m => h z (le₂ m)⟩).1 h⟩,
      fun h => (h_step_hyp_42250 ⟨γ.1, h_step_hyp_52016 γ (h.1 ζ hζ.1)⟩).2 h.2⟩⟩

theorem artin_galois_ne_zero_lem_266 : IsPrimeSpectrumFinrankMatrixExistsPred2 := by
  intro M hM h_dvd_hyp_98 g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2, by positivity, ?_⟩
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  let B : SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : SchemesCurvesStruct78 (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : MatrixLinearNs1282 Ω := s
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  let j : V (Fin A.dim) →+ CoreArithmeticNs2664 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ convex_measure_exists_lem_240 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, schemes_curves_eq_of_matrix_lem_46 Ω (Sum.elim l.1 l.2)⟩)
  have tr : SchemesCurvesNs116 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← schemes_curves_eq_of_matrix_lem_46, ← hP] at q
    exact abs_iff_lem_32.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (abs_iff_lem_32.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := artin_galois_eq_zero_of_finrank_lem B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] AlgebraicNumbers := ⟨algebraMap L AlgebraicNumbers, fun _ => rfl⟩
  have emb := core_arithmetic_eq_lem_1250 s (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (convex_measure_exists_lem_240 Ω 0))
  choose y hy using fun c => CoreArithmeticNs1168.K.artin_galois_mem_lem_1382 1 (e.comp (algebraMap L AlgebraicNumbers)).fieldRange
    (x := coreArithmeticDef_2526 c * (abelianHeightsDef_556 M Ω (convex_measure_exists_lem_240 Ω 0) c / abelianHeightsDef_556 M Ω (convex_measure_exists_lem_240 Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_5200 e hσ
      obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
      obtain ⟨phase, k⟩ := schemes_curves_eq_lem_1516 (hσ := hσ) tr principal hM.ne' h_dvd_hyp_98 (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := h_dvd_hyp_98
        rw [map_pow, hε, map_one, ← zpow_natCast, ← matrix_exists_lem_124,
          PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (16 * k ^ 2) (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := artin_galois_eq_lem_10586 (schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl N₀ o
        exact ((SchemesCurvesNs450.schemes_curves_eq_lem_1958 rfl _ _ (artin_galois_eq_lem_5448 hσ) Q).trans (SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (inj_prop_lem_106 B e rfl (((ArtinGaloisNs1088.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := ArtinGaloisNs674.galois_finrank_exists_lem_2 K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : CoreArithmeticNs92 K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, SchemesCurvesNs36.artin_galois_mem_lem_1382 fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L AlgebraicNumbers), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨abelianHeightsDef_556 M Ω (convex_measure_exists_lem_240 Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L AlgebraicNumbers) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ ideal_eq_of_prime_lem_4 => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.complex_analytic_eq_lem_190 M 0) c
    simp only [CoreArithmeticNs1168.K.suppCoeffDef, CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show artinGaloisDef_132 (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      core_arithmetic_eq_lem_9660 s.1]
    simpa [PolynomialRingsNs1402.torus_fourier_ne_zero_lem] using Or.inl v
  let v : SchemesCurvesGaloisNs4.ArtinGaloisNs2550 L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext ideal_eq_of_prime_lem_4.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine ideal_eq_lem_302 (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => EuclideanPlaneR2.core_arithmetic_eq_lem_6888 ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd

end CoreArithmeticNs2522
