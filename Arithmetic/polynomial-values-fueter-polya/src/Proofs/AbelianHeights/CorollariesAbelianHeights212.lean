module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.AbelianHeights.CorollariesAbelianHeights182Part2
public import Proofs.AbelianHeights.CorollariesMvpolyPoly690
public import Proofs.AbelianHeights.CorollariesZmodNeZeroPart3
public import Proofs.AbelianHeights.CorollariesZmodEq668
public import Proofs.MatrixLinear.CorollariesZmodEqZero
public import Proofs.AbelianHeights.CorollariesAbelianHeights182
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph220
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private lemma abelian_heights_prop_lem_212 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

open Classical in
private lemma abelian_heights_eq_lem_2882 {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    σ (abelianHeightsDef_476 k p W P) =
      abelianHeightsDef_476 k p W (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P) := by
  fin_cases k <;>
  simp only [abelianHeightsDef_476, abelian_heights_prop_lem_212, map_mul, map_div₀, map_add, map_pow, map_natCast, map_ofNat,
    AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]

private lemma abelian_heights_lt_lem_100 {M : Type} [Field M]
    (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma abelian_heights_ne_zero_of_matrix_det_lem_6 {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact core_arithmetic_eq_lem_15176 ((smul_eq_zero.1 this).resolve_left hB)

private lemma abelian_heights_ne_zero_lem_90 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : CoreArithmeticNs3616 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h0
    simp at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    have hc : g 1 0 = 0 := by
      rcases core_arithmetic_eq_of_has_deriv_lem with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using core_arithmetic_eq_of_has_deriv_lem_2
    have diff_det_eq_of_matrix_lem_6 := g.2
    rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
    simp [hc, hd] at diff_det_eq_of_matrix_lem_6
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma core_arithmetic_iff_lem_136 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : CoreArithmeticNs3616 X τ σ)
    (hY : CoreArithmeticNs3616 Y σ ρ) : CoreArithmeticNs3616 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma abelian_heights_prop_of_matrix_lem_4 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : CoreArithmeticNs3616 A τ τ) : CoreArithmeticNs3616 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  core_arithmetic_iff_lem_136 (core_arithmetic_iff_lem_136 (abelian_heights_ne_zero_lem_90 g⁻¹ (inv_smul_smul g τ)) h) (abelian_heights_ne_zero_lem_90 g rfl)

private lemma abelian_heights_prop_of_matrix_lem_10 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : CoreArithmeticNs3616 X τ τ) :
    CoreArithmeticNs3616 X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma abs_eq_lem_1528 {c : ℕ} (hc : c = 0 ∨ c = 1728) : discrMatrixDef (abelianHeightsDef_154 c) = c := by
  rcases hc with rfl | rfl
  · have h : abelianHeightsDef_154 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [abelianHeightsDef_154, UpperHalfPlane.ρ]
    rw [h, core_arithmetic_eq_zero_lem_18]
    simp
  · have h : abelianHeightsDef_154 1728 = UpperHalfPlane.I := by simp [abelianHeightsDef_154]
    rw [h, matrix_linear_eq_lem_4524]
    norm_num

private lemma abelian_heights_eq_lem_1272 {F F' : Type} [Field F] [Field F'] (f : F →+* F') (W : WeierstrassCurve F) :
    jInv (W.map f) = f (jInv W) := by
  simp [jInv, map_div₀, map_pow]

private lemma abelian_heights_exists_lem_82 (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • abelianHeightsDef_154 c) = g • abelianHeightsDef_154 c) :
    ∃ U₀ ∈ combinatoricsGraphDef_220 c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (combinatorics_graph_iff_lem_502 c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_16 (hT : AbelianHeightsStruct128) {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hj : (jInv W = 0 ∧ l % 3 = 1) ∨ (jInv W = 1728 ∧ l % 4 = 1))
    (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (h_matrix_hyp_50 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_hyp_4242 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix_hyp_50.mulVec v)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ CoreArithmeticNs3616 A' τ τ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix_hyp_50 := by
  classical
  have h_le_hyp_1826 : 7 ≤ p := by omega
  obtain ⟨Λ, hΛ, h_step_hyp_29034, -⟩ := id hτ
  have h_ne_zero_hyp_1772 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_step_hyp_38926 : discrMatrixDef τ = (ι.comp (algebraMap K L)) (jInv W) := by
    rw [abelian_heights_eq_lem_1470 hT.zmodDef_170 _ h_ne_zero_hyp_1772 Λ hΛ τ h_step_hyp_29034, abelian_heights_eq_lem_1272]
  obtain ⟨c, hc, hjc, polynomial_rings_eq_lem_148⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv W = c ∧
      ((c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Or.inl rfl, by simpa using h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨1728, Or.inr rfl, by rw [h1]; norm_num, Or.inr ⟨by norm_num, h2⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • abelianHeightsDef_154 c = τ :=
    (hT.card_prod_le_lem_2.2 _ _).1 (by rw [abs_eq_lem_1528 hc, h_step_hyp_38926, hjc, map_natCast])
  obtain ⟨A₀, hA₀, h_step_hyp_24930⟩ := matrix_det_eq_of_prime_lem c l hl polynomial_rings_eq_lem_148
  set A : Matrix (Fin 2) (Fin 2) ℤ := g.1 * (A₀ * (g⁻¹).1) with h_step_hyp_60346
  have hA : A.det = l := by
    rw [h_step_hyp_60346, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA₀, one_mul, mul_one]
  have h_mem_hyp_3518 : CoreArithmeticNs3616 A τ τ := by
    rw [← hg]
    exact abelian_heights_prop_of_matrix_lem_4 g h_step_hyp_24930
  set k := IsPrimeSpectrumEqZeroPred c with hk
  set Ξ : (Fin 2 → ZMod p) → L := fun v => abelianHeightsDef_476 k p W (e v) with h_step_hyp_15710
  have h_step_hyp_60028 : ∀ v, v ≠ 0 → ι (Ξ v) = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ := fun v core_arithmetic_eq_lem_15176 =>
    abelian_heights_prop_of_prime_inj_lem_2 ι p W e he τ hτ hΔ k v core_arithmetic_eq_lem_15176
  have h_log_height_eq_hyp_10 : ((l : 𝓞 L)) ∈ w.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 combinatorics_graph_ne_zero_lem_98)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have core_arithmetic_eq_lem_23628 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals omega
  have h_step_hyp_16442 : ((6 * p : ℕ) : 𝓞 L) ∉ w.asIdeal := by
    intro core_arithmetic_eq_lem_23628
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
    push_cast at h' core_arithmetic_eq_lem_23628
    have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_log_height_eq_hyp_10) (Ideal.mul_mem_right _ _ core_arithmetic_eq_lem_23628)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hint : ∀ v, v ≠ 0 → w.valuation L (Ξ v) ≤ 1 := fun v core_arithmetic_eq_lem_15176 =>
    val_le_of_prime_spectrum_matrix_lem hT ι p w hl τ A hA h_mem_hyp_3518 k v core_arithmetic_eq_lem_15176 _ (h_step_hyp_60028 v core_arithmetic_eq_lem_15176)
  have h_step_hyp_49662 : ∀ v, σ (Ξ v) = Ξ (h_matrix_hyp_50.mulVec v) := fun v => by
    simp only [h_step_hyp_15710, abelian_heights_eq_lem_2882, h_step_hyp_4242]
  have coeff_ne_zero_of_val_lem : ∀ v, v ≠ 0 → h_matrix_hyp_50.mulVec v ≠ 0 := by
    intro v core_arithmetic_eq_lem_15176 h
    have h1 := h_step_hyp_4242 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W)
      (f := (σ : L →ₐ[K] L)) (by rw [h1, map_zero])
    exact core_arithmetic_eq_lem_15176 (he.1 (by rw [h2, map_zero]))
  have h_coeff_sum_eq_hyp_2 : ∀ v, v ≠ 0 → w.valuation L (Ξ (h_matrix_hyp_50.mulVec v) - Ξ v ^ l) < 1 := fun v core_arithmetic_eq_lem_15176 => by
    rw [← h_step_hyp_49662 v]
    exact hσ _ (hint v core_arithmetic_eq_lem_15176)
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → w.valuation L (Ξ a - Ξ b) < 1 →
      ∃ U : SL(2, ℤ), U • τ = τ ∧ b = (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    refine hab.ne (abelian_heights_prop_of_prime_spectrum_ideal_lem_8 hT ι p h_le_hyp_1826 w h_step_hyp_16442 c g Ξ
      (fun v core_arithmetic_eq_lem_15176 => by rw [hg]; exact h_step_hyp_60028 v core_arithmetic_eq_lem_15176) a b ha hb fun U hU => hcon U ?_)
    rwa [hg] at hU
  set μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := (combinatoricsGraphDef_220 c).image
    fun U₀ => ((g * U₀ * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p)
    with hμ
  have h_card_le_hyp_410 : μ.card ≤ 6 := Finset.card_image_le.trans (card_le_lem_674 c)
  have h_step_hyp_24230 : ∀ U : SL(2, ℤ), U • τ = τ → U.1.map ((↑) : ℤ → ZMod p) ∈ μ := by
    intro U hU
    rw [← hg] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := abelian_heights_exists_lem_82 c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  obtain ⟨V₁, hV₁⟩ : ∃ V, V ∈ μ := ⟨_, Finset.mem_image_of_mem _ (combinatorics_graph_lt_lem_298 c)⟩
  have h_exists_hyp_272 : ∀ V ∈ μ, ∃ U : SL(2, ℤ), CoreArithmeticNs3616 U.1 τ τ ∧
      U.1.map ((↑) : ℤ → ZMod p) = V := by
    intro V hV
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨g * U₀ * g⁻¹, abelian_heights_ne_zero_lem_90 _ ?_, rfl⟩
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, (combinatorics_graph_iff_lem_502 c U₀).2 hU₀]
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have h_lt_hyp_1120 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have mvpoly_poly_coeff_eq_lem_106 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z := fun _ => rfl
  have h_det_le_hyp_12 : B.det = l := by
    rw [hB, mvpoly_poly_coeff_eq_lem_106, ← RingHom.map_det, hA]
    simp
  have h_exists_hyp_30 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    abelian_heights_ne_zero_of_matrix_det_lem_6 (h_det_le_hyp_12 ▸ h_lt_hyp_1120) core_arithmetic_eq_lem_15176
  have h_step_hyp_10546 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) :=
    fun X Y => by rw [mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, map_mul]
  rcases val_zmod_ne_zero_of_prime_spectrum_ideal_lem hT ι p l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 w h_log_height_eq_hyp_10 τ A hA h_mem_hyp_3518 k Ξ h_step_hyp_60028 with h1 | h2
  ·
    have matrix_linear_exists_lem_288 : ∀ a, ∃ U ∈ μ, h_matrix_hyp_50.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hc : w.valuation L (Ξ (B.mulVec a) - Ξ (h_matrix_hyp_50.mulVec a)) < 1 :=
        abelian_heights_lt_lem_100 _ (h1 a ha) (by rw [Valuation.map_sub_swap]; exact h_coeff_sum_eq_hyp_2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ (h_exists_hyp_30 a ha) (coeff_ne_zero_of_val_lem a ha) hc
      exact ⟨_, h_step_hyp_24230 U hU, heq⟩
    obtain ⟨V, hV, h_eq_hyp_9254⟩ := hT.linear p μ h_matrix_hyp_50 B h_le_hyp_1826 h_card_le_hyp_410 matrix_linear_exists_lem_288
    obtain ⟨U, h_step_hyp_18396, rfl⟩ := h_exists_hyp_272 V hV
    refine ⟨U.1 * A, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hA, one_mul],
      core_arithmetic_iff_lem_136 h_mem_hyp_3518 h_step_hyp_18396, ?_⟩
    rw [h_step_hyp_10546, h_eq_hyp_9254]
  ·
    have matrix_linear_exists_lem_288 : ∀ a, ∃ U ∈ μ, (h_matrix_hyp_50 * B).mulVec a =
        U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero h_lt_hyp_1120 ha
      have hc : w.valuation L (Ξ ((l : ZMod p) • a) - Ξ (h_matrix_hyp_50.mulVec (B.mulVec a))) < 1 := by
        rw [Valuation.map_sub_swap]
        exact abelian_heights_lt_lem_100 _ (h_coeff_sum_eq_hyp_2 _ (h_exists_hyp_30 a ha)) (h2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ hla (coeff_ne_zero_of_val_lem _ (h_exists_hyp_30 a ha)) hc
      refine ⟨_, h_step_hyp_24230 U hU, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    obtain ⟨V, hV, h_eq_hyp_9254⟩ := hT.linear p μ (h_matrix_hyp_50 * B) _ h_le_hyp_1826 h_card_le_hyp_410 matrix_linear_exists_lem_288
    have h_step_hyp_41612 : h_matrix_hyp_50 = V * B.adjugate := by
      have h3 : (l : ZMod p) • h_matrix_hyp_50 = (l : ZMod p) • (V * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) h_eq_hyp_9254
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, h_det_le_hyp_12, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ h_lt_hyp_1120 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, RingHom.map_adjugate]
    have h_det_hyp_16 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    obtain ⟨U, h_step_hyp_18396, rfl⟩ := h_exists_hyp_272 V hV
    refine ⟨U.1 * A.adjugate, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, h_det_hyp_16, one_mul],
      core_arithmetic_iff_lem_136 (abelian_heights_prop_of_matrix_lem_10 h_mem_hyp_3518) h_step_hyp_18396, ?_⟩
    rw [h_step_hyp_10546, hadj, h_step_hyp_41612]

end Corollaries
