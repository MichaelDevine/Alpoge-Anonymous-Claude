import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.SchemesCurves.TPrimeSpectrumIdeal

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace ArtinGaloisNs1948

open AlgebraicGeometry CategoryTheory

section
variable [Algebra AlgebraicNumbers ℂ] {K L : Ground}

theorem convex_measure_iff_lem_118 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : ConvexMeasureFixedNs σ L) : σ ∈ SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 ((algebraMap AlgebraicNumbers ℂ) '' (K : Set AlgebraicNumbers)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem artin_galois_iff_lem_4 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : ConvexMeasureFixedNs σ L) : (σ : ℂ →+* ℂ).comp (ArtinGaloisStruct12 K) = ArtinGaloisStruct12 K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem artin_galois_iff_lem_528 {A : Arithmetic2.AbelianHeights.AbelianVariety K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (ArtinGaloisStruct12 K) = ArtinGaloisStruct12 K)
    {P P' : A.points_2 (ArtinGaloisStruct12 K)} : IsImage σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem finrank_sum_le_of_prime_spectrum_ideal_lem_2 (K L : AlgClosureLoc10) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (ArtinGaloisNs2550 K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ CoreArithmeticNs1746 w D.factorial → ∀ g, IsCoreArithmeticLePred428 w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + ArtinGaloisNs2628.IsPrimeSpectrumIdealFinrankLePred2 D : ℕ)) := by
  have r := ArtinGaloisNs2628.ideal_norm_ideal_le_of_finrank_lem K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + ArtinGaloisNs2628.IsPrimeSpectrumIdealFinrankLePred2 D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem combinatorics_graph_le_lem_22 (G D : ℕ) : Fintype.card (MatrixLinearNs1568 (Fin G) 4) * wittSubspaceDef_174 G 4 ≤ abelianHeightsDef_440 G D := by
  simp only [abelianHeightsDef_440, MatrixLinearNs1568, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + wittSubspaceDef_174 G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : wittSubspaceDef_174 G 4 ≤ G + wittSubspaceDef_174 G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + wittSubspaceDef_174 G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * wittSubspaceDef_174 G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem artin_galois_le_lem_8 (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * coreArithmeticDef_2762 G 1 M := by
  unfold coreArithmeticDef_2762
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {h_le_hyp_2858 C' D F₁ F₂ : ℕ} {s abelianHeightsDef_568 matrixLinearDef_724 hgt ln : ℝ} (h_le_hyp_654 : 1 ≤ h_le_hyp_2858) (s₀ : 0 ≤ s) (h_le_hyp_1346 : 0 ≤ abelianHeightsDef_568) (h_le_hyp_7026 : 0 ≤ matrixLinearDef_724)
    (h_finrank_le_hyp_120 : matrixLinearDef_724 ≤ D * (s + abelianHeightsDef_568 + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + matrixLinearDef_724)) (hn : ln ≤ h_le_hyp_2858 * (1 + hgt)) :
    max ln matrixLinearDef_724 ≤ (h_le_hyp_2858 * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + abelianHeightsDef_568) := by
  push_cast at h_finrank_le_hyp_120 ⊢
  have h_le_hyp_10432 : (1 : ℝ) ≤ h_le_hyp_2858 := Nat.one_le_cast.2 h_le_hyp_654
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + abelianHeightsDef_568)
  have hQ : 1 + matrixLinearDef_724 ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + abelianHeightsDef_568) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right h_le_hyp_7026 |>.trans hQ
  have e : (h_le_hyp_2858 : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + abelianHeightsDef_568) = h_le_hyp_2858 * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ h_le_hyp_2858 * (1 + hgt) := hn
      _ ≤ h_le_hyp_2858 * (1 + C' * (1 + matrixLinearDef_724)) := by gcongr
      _ ≤ h_le_hyp_2858 * ((C' + 1) * (1 + matrixLinearDef_724)) := by gcongr; nlinarith
      _ ≤ h_le_hyp_2858 * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc matrixLinearDef_724 ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ h_le_hyp_2858 * (C' + 1) * R := by gcongr; linarith

end ArtinGaloisNs1948

open AlgebraicGeometry CategoryTheory ArtinGaloisNs1948 in
theorem core_arithmetic_eq_lem_1296 : IsAbelianHeightsExistsPred160 → CoreArithmeticNs1424 → IsAbelianHeightsIffPred18 → IsFinrankExistsPred196 → SchemesCurvesNs426 → IsAbelianHeightsExistsPred58 → CardNatDegStruct →
    ArtinGaloisNs2880 → IsMonoNeZeroPred := by
  intro principal core_arithmetic_eq_lem_12216 schemes_curves_eq_lem_510 kernel inertia h_step_hyp_59992 denom generic core_arithmetic_eq_lem_4442 M₀ C mono h_step_hyp_8892 theta K _ A S good
    h_step_hyp_33374
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  let B : SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := core_arithmetic_exists_lem_1310 B (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨m, ⟨IsDiffOnDiffCardEqZeroPred⟩⟩ := (schemes_curves_eq_lem_1878.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := core_arithmetic_eq_lem_11004 K B e m IsDiffOnDiffCardEqZeroPred.artin_galois_iff_of_mvpoly_poly_lem_72 U t u hu
  obtain ⟨X, hX⟩ := schemes_curves_eq_lem_1654 K B e m IsDiffOnDiffCardEqZeroPred.artin_galois_iff_of_mvpoly_poly_lem_72 U t u hu k Z
  have inf := inertia K B e m IsDiffOnDiffCardEqZeroPred.artin_galois_iff_of_mvpoly_poly_lem_72 U t u hu k Z X hX
  have artinGaloisDef_678 := matrix_linear_eq_lem_1464 matrix_linear_eq_lem_5830
  have sU := matrix_linear_eq_lem_13430 matrix_linear_eq_lem_5830
  have lift := (schemes_curves_eq_lem_2054 matrix_linear_eq_lem_5830 artinGaloisDef_678 sU) K B e m IsDiffOnDiffCardEqZeroPred.artin_galois_iff_of_mvpoly_poly_lem_72 U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := abelianHeightsDef_208 M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := core_arithmetic_eq_lem_12216 _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) h_step_hyp_33374
  have M₀' : M ≠ 0 := mul_ne_zero (h_step_hyp_8892 G) (by positivity)
  have log_height_le_lem_26 : 4 * (wittSubspaceDef_174 G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, IsPolyCoeffNatDegLePred6, h_mem_hyp_2812, hzi, h_step_hyp_49662⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, h_lin_indep_not_hyp⟩ := h_step_hyp_59992 G M L z hzi M₀' log_height_le_lem_26
  set D := finrank ℚ K * coreArithmeticDef_2762 G 1 M with hD
  obtain ⟨n, n₀, hn, matrix_linear_le_lem_250, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' log_height_le_lem_26 f D hf IsPolyCoeffNatDegLePred6
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [h_mem_hyp_2812] at hf h_lin_indep_not_hyp matrix_linear_le_lem_250 heq
  have core_arithmetic_prop_lem_2620 : ∀ w ∉ S, ¬ CoreArithmeticNs1746 w D.factorial → ∀ g : CoreArithmeticNs92 K, IsCoreArithmeticLePred428 w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw h_le_hyp_2874 g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := SchemesCurvesNs286.T.prime_spectrum_ideal_prop_lem e g.1
    have h_step_hyp_17352 : σ ∈ SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' (K : Set AlgebraicNumbers)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have h_step_hyp_53480 : ArtinGaloisNs3078 B w := fun g' ⟨E', h_exp_le_hyp_114⟩ j P hj hP => by
      let γ : AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ AlgebraicNumbers), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := h_exp_le_hyp_114 y hy
        rwa [pow_one] at this⟩ j P (by simpa [CoreArithmeticNs1746] using hj) hP
    have IsProdLePred14 := (sl.2 ⟨σ, h_step_hyp_17352⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, h_step_hyp_17352⟩ h_step_hyp_53480 hE hσ)
    have coeffDef_22 : D < E.p := by
      by_contra h
      exact h_le_hyp_2874 ((val_iff_lem_74 E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := artin_galois_le_lem_8 G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (h_step_hyp_49662 ⟨σ, h_step_hyp_17352⟩).2 fun y hy => IsProdLePred14 _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.absDef_314.polynomial_rings_prop_lem_1754
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.schemes_curves_eq_lem_2768, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have h_step_hyp_27694 : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : ConvexMeasureFixedNs σ L) b b', W.IsArtinGaloisExistsPred326 ⟨σ, convex_measure_iff_lem_118 hKL h⟩ b b' ↔ IsArtinGaloisExistsPred326 (matrixDef_636 W.Ω) σ b b' :=
    fun σ h b b' => schemes_curves_eq_lem_510 G _ W ⟨σ, convex_measure_iff_lem_118 hKL h⟩ b b' ((h_step_hyp_49662 ⟨σ, convex_measure_iff_lem_118 hKL h⟩).1 (convex_measure_iff_lem_118 le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), MatrixLinearNs1568 (Fin G) 4, inferInstance, inferInstance, G, wittSubspaceDef_174 G 4, n,
    ⟨{ p := matrixDef_636 W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       combinatorics_graph_ne_zero_lem_304 := fun b h => by
         obtain ⟨i, hi⟩ := (artinGaloisDef_914 _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [h_step_hyp_27694]
         exact hx a
       prop_fld_2166 := fun σ h b => (artinGaloisDef_678 _ _ _ W ⟨σ, convex_measure_iff_lem_118 hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       prop_fld_1766 := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (matrix_linear_eq_lem_10620 matrix_linear_eq_lem_5830 artinGaloisDef_678 sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       prop_fld_108 := fun σ h b b' hb => (artin_galois_iff_lem_528 (artin_galois_iff_lem_4 hKL h)).2
         ((lift.2.2 ⟨σ, convex_measure_iff_lem_118 hKL h⟩ _ _).1 ((sl.2 ⟨σ, convex_measure_iff_lem_118 hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       prop_fld_1880 := fun σ h a a' ha => (iff σ h _ _).1 (ConvexMeasureNs1498.polynomial_rings_eq_lem_6800 (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, convex_measure_iff_lem_118 hKL h⟩ _ _).2 (by
           have h₁ := congrArg ArtinGaloisNs1088.artinGaloisDef_16 (hx a)
           have h₂ := congrArg ArtinGaloisNs1088.artinGaloisDef_16 (hx a')
           exact h₂.trans (((artin_galois_iff_lem_528 (artin_galois_iff_lem_4 hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       schemes_curves_eq_lem_3618 := matrix_linear_le_lem_250
       dependent := h_lin_indep_not_hyp
       equations := ⟨u₀, l, Φ, heq⟩
       generic := by
         obtain ⟨b, hb₁, hb₂, h_ideal_exists_hyp⟩ := generic K B e m IsDiffOnDiffCardEqZeroPred.artin_galois_iff_of_mvpoly_poly_lem_72 U t u hu k Z X G W χ f hX
           (fun a => ⟨_, h_step_hyp_27694 a⟩) hf
         obtain ⟨χ', hχ'⟩ := (core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.2.1 (Z.cover (χ.real b)) h_ideal_exists_hyp
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (combinatorics_graph_le_lem_22 G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have h_le_hyp_7026 : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) h_le_hyp_7026 (finrank_sum_le_of_prime_spectrum_ideal_lem_2 K L D S hKL IsPolyCoeffNatDegLePred6 core_arithmetic_prop_lem_2620) hh hn

end CoreArithmeticNs2522.RelativeForm
