module
public import Proofs.AbelianHeights.CorollariesMvpolyPoly690
public import Proofs.AbelianHeights.CorollariesAbelianHeights182Part2
public import Proofs.AbelianHeights.CorollariesZmod226Part2
public import Proofs.AbelianHeights.CorollariesZmodNeZeroPart3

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

private lemma val_eq_of_prime_spectrum_ideal_lem_6 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma abelian_heights_lt_lem_100 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma abelian_heights_lt_lem_80 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma abelian_heights_ne_zero_of_matrix_det_lem_6 {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact core_arithmetic_eq_lem_15176 ((smul_eq_zero.1 this).resolve_left hB)

private lemma abelian_heights_prop_of_matrix_lem_12 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : CoreArithmeticNs3616 X τ τ) :
    CoreArithmeticNs3616 (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma abelian_heights_prop_of_matrix_lem_10 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : CoreArithmeticNs3616 X τ τ) :
    CoreArithmeticNs3616 X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma val_eq_lem_288 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : valPrimeSpectrumDef_6 v x = 0) : v.valuation F x = 1 := by
  have coeff_ne_zero_of_val_lem : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valPrimeSpectrumDef_6 at h
  rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma abelian_heights_eq_lem_280 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem abelian_heights_prop_of_prime_spectrum_ideal_norm_lem (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (h_matrix_hyp_50 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_hyp_4242 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix_hyp_50.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (h_ne_zero_hyp_1692 : ∀ v, v ≠ 0 → ιM (X v) = abelianHeightsDef_274 0 p * absZmodDef_24 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (abelianHeightsDef_476 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ CoreArithmeticNs3616 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix_hyp_50 := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => abelianHeightsDef_476 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, zmodDef_48⟩ := val_eq_of_prime_spectrum_ideal_lem_6 hw'
  have h_val_hyp_92 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have h_step_hyp_49662 : ∀ v, σ (Y v) = Y (h_matrix_hyp_50.mulVec v) := by
    intro v
    simp only [hY, ← h_step_hyp_4242 v, abelianHeightsDef_476, abelian_heights_prop_lem_212, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have coeff_ne_zero_of_val_lem : ∀ v, v ≠ 0 → h_matrix_hyp_50.mulVec v ≠ 0 := by
    intro v core_arithmetic_eq_lem_15176 h
    have h1 := h_step_hyp_4242 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact core_arithmetic_eq_lem_15176 (he (by rw [h2, map_zero]))
  have h_coeff_sum_eq_hyp_2 : ∀ v, v ≠ 0 → v' (X (h_matrix_hyp_50.mulVec v) - X v ^ l) < 1 := by
    intro v core_arithmetic_eq_lem_15176
    have h_step_hyp_62276 : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v core_arithmetic_eq_lem_15176).le (hint v core_arithmetic_eq_lem_15176))
    have hL : w.valuation L (Y (h_matrix_hyp_50.mulVec v) - Y v ^ l) < 1 := by
      rw [← h_step_hyp_49662 v]
      refine hσ _ ?_
      have h0 := h_step_hyp_62276
      rw [zmodDef_48, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (h_matrix_hyp_50.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, zmodDef_48, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (h_matrix_hyp_50.mulVec v) - algebraMap L M (Y (h_matrix_hyp_50.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176)
    exact abelian_heights_lt_lem_100 v' (abelian_heights_lt_lem_100 v' h1 hM)
      (abelian_heights_lt_lem_80 v' h_step_hyp_62276 (hXY v core_arithmetic_eq_lem_15176) l)
  have h_ne_zero_hyp_1676 : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have h_lt_hyp_1120 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_det_le_hyp_12 : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have h_exists_hyp_30 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    abelian_heights_ne_zero_of_matrix_det_lem_6 (h_det_le_hyp_12 ▸ h_lt_hyp_1120) core_arithmetic_eq_lem_15176
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have h_step_hyp_43126 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases val_zmod_ne_zero_of_prime_spectrum_ideal_lem hT ιM p l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 w' h_val_hyp_92 τ₀ A hA h_mem_hyp_3518 0 X h_ne_zero_hyp_1692 with h1 | h2
  ·
    have matrix_linear_exists_lem_288 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        h_matrix_hyp_50.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (h_matrix_hyp_50.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact abelian_heights_lt_lem_100 v' (h_coeff_sum_eq_hyp_2 a ha) h3
      rcases h_ne_zero_hyp_1676 _ _ (coeff_ne_zero_of_val_lem a ha) (h_exists_hyp_30 a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ h_matrix_hyp_50 B hp hμ matrix_linear_exists_lem_288
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, h_mem_hyp_3518, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], abelian_heights_prop_of_matrix_lem_12 h_mem_hyp_3518, ?_⟩
      rw [h_step_hyp_43126, hMU, neg_one_mul]
  ·
    have matrix_linear_exists_lem_288 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (h_matrix_hyp_50 * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero h_lt_hyp_1120 ha
      have hc : v' (X (h_matrix_hyp_50.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        abelian_heights_lt_lem_100 v' (h_coeff_sum_eq_hyp_2 _ (h_exists_hyp_30 a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases h_ne_zero_hyp_1676 _ _ (coeff_ne_zero_of_val_lem _ (h_exists_hyp_30 a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (h_matrix_hyp_50 * B) _ hp hμ matrix_linear_exists_lem_288
    have h_step_hyp_41612 : h_matrix_hyp_50 = U * B.adjugate := by
      have h3 : (l : ZMod p) • h_matrix_hyp_50 = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, h_det_le_hyp_12, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ h_lt_hyp_1120 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have h_det_hyp_16 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, h_det_hyp_16, abelian_heights_prop_of_matrix_lem_10 h_mem_hyp_3518, by rw [hadj, h_step_hyp_41612, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at h_step_hyp_41612
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, h_det_hyp_16], abelian_heights_prop_of_matrix_lem_12 (abelian_heights_prop_of_matrix_lem_10 h_mem_hyp_3518), ?_⟩
      rw [h_step_hyp_43126, hadj, h_step_hyp_41612, neg_one_mul]

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_12 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_hyp_62016 : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : jInv W ≠ 0 ∧ jInv W ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv W) = 0 ∧ valPrimeSpectrumDef_6 q (jInv W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : IsPrimeSpectrumPropPred18 l w σ) (h_matrix_hyp_50 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_hyp_4242 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix_hyp_50.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀) (j₀ : M)
    (prop_fld_236 : ιM j₀ = discrMatrixDef τ₀) (h_eq_hyp_3334 : w'.valuation M (algebraMap L M (algebraMap K L (jInv W)) - j₀) < 1)
    (h_step_hyp_10114 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀ ∧
      w'.valuation M (algebraMap L M (abelianHeightsDef_476 k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ CoreArithmeticNs3616 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix_hyp_50 := by
  have h_le_hyp_1826 : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (h_step_hyp_10114 0 v h) with hX
  have h_ne_zero_hyp_1692 : ∀ v, v ≠ 0 → ιM (X v) = abelianHeightsDef_274 0 p * absZmodDef_24 0 p v τ₀ := fun v core_arithmetic_eq_lem_15176 => by
    simp only [hX, core_arithmetic_eq_lem_15176, dite_false]
    exact (Classical.choose_spec (h_step_hyp_10114 0 v core_arithmetic_eq_lem_15176)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (abelianHeightsDef_476 0 p W (e v)) - X v) < 1 := fun v core_arithmetic_eq_lem_15176 => by
    simp only [hX, core_arithmetic_eq_lem_15176, dite_false]
    exact (Classical.choose_spec (h_step_hyp_10114 0 v core_arithmetic_eq_lem_15176)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := val_eq_of_prime_spectrum_ideal_lem_6 hw
  obtain ⟨n₂, hn₂, hval₂⟩ := val_eq_of_prime_spectrum_ideal_lem_6 hw'
  have hunit : ∀ x : K, x ≠ 0 → valPrimeSpectrumDef_6 q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, val_eq_lem_288 hx h, one_pow, one_pow]
  have h_val_hyp_84 : w'.valuation M j₀ = 1 :=
    abelian_heights_eq_lem_280 _ (hunit _ hj.1 hj.2.2.1) h_eq_hyp_3334
  have h_val_hyp_242 : w'.valuation M (j₀ - 1728) = 1 := by
    refine abelian_heights_eq_lem_280 _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using h_eq_hyp_3334
  have h_val_hyp_92 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 combinatorics_graph_ne_zero_lem_98)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have core_arithmetic_eq_lem_23628 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have h_step_hyp_16442 : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro core_arithmetic_eq_lem_23628
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' core_arithmetic_eq_lem_23628
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_val_hyp_92) (Ideal.mul_mem_right _ _ core_arithmetic_eq_lem_23628)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact abelian_heights_prop_of_prime_spectrum_ideal_norm_lem hT p h_le_hyp_1826 W e he.1 l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 ιM q hq w hw w' hw' σ hσ h_matrix_hyp_50 h_step_hyp_4242
    τ₀ A hA h_mem_hyp_3518 X h_ne_zero_hyp_1692 hXY
    (fun v core_arithmetic_eq_lem_15176 => val_le_of_prime_spectrum_matrix_lem hT ιM p w' hl τ₀ A hA h_mem_hyp_3518 0 v core_arithmetic_eq_lem_15176 (X v) (h_ne_zero_hyp_1692 v core_arithmetic_eq_lem_15176))
    (fun a b ha hb hab hab' =>
      abelian_heights_prop_of_prime_spectrum_ideal_lem_2 hT ιM p h_le_hyp_1826 w' h_step_hyp_16442 τ₀ j₀ prop_fld_236 h_val_hyp_84 h_val_hyp_242 X h_ne_zero_hyp_1692 a b ha hb hab hab')

end Corollaries
