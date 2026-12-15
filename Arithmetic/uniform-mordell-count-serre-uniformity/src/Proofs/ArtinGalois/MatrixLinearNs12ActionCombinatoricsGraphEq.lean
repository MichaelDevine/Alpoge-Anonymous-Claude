module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

namespace ArtinGaloisActionNs

open Corollaries AbcStatement IsDedekindDomain NumberField WeierstrassCurve Matrix
open scoped Classical

section WittSubspaceNs1140

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem combinatorics_graph_eq_zero_of_prime_spectrum_lem : valPrimeSpectrumDef_6 v (1 : K) = 0 := by
  simp [valPrimeSpectrumDef_6]

theorem abelian_heights_eq_lem_828 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : valPrimeSpectrumDef_6 v (a * b) = valPrimeSpectrumDef_6 v a + valPrimeSpectrumDef_6 v b := by
  rw [valPrimeSpectrumDef_6, valPrimeSpectrumDef_6, valPrimeSpectrumDef_6, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem sum_prod_mem_lem_44 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    valPrimeSpectrumDef_6 v (∏ i ∈ s, f i) = ∑ i ∈ s, valPrimeSpectrumDef_6 v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_of_prime_spectrum_lem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      abelian_heights_eq_lem_828 v (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem artin_galois_eq_zero_of_val_lem {x : K} (hx : v.valuation K x = 1) (n : ℕ) :
    valPrimeSpectrumDef_6 v (x ^ n) = 0 := by
  simp [valPrimeSpectrumDef_6, map_pow, hx]

end WittSubspaceNs1140

theorem val_lt_of_prime_spectrum_lem_4 {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (w' : HeightOneSpectrum (𝓞 K)) (e : ℕ), e ∣ Module.finrank F K ∧
      ∀ x : F, valPrimeSpectrumDef_6 w' (algebraMap F K x) = e * valPrimeSpectrumDef_6 w x := by
  obtain ⟨⟨P, hPp, hPl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 K)))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P
  let w' : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hPl
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_, fun x => ?_⟩
  · let : MulSemiringAction Gal(K/F) (𝓞 K) := IsIntegralClosure.MulSemiringAction (𝓞 F) F K (𝓞 K)
    have := IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
    have mvpoly_poly_coeff_eq_lem_106 : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) w.asIdeal ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact w.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _ mvpoly_poly_coeff_eq_lem_106,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal Gal(K/F),
      ← IsGalois.card_aut_eq_finrank,
      ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn w.asIdeal (𝓞 K) Gal(K/F)]
    exact (dvd_mul_right _ _).mul_left _
  · rw [valPrimeSpectrumDef_6, valPrimeSpectrumDef_6, ← HeightOneSpectrum.valuation_liesOver K w w' x, WithZero.log_pow]
    simp

section Action

variable {F : Type} [Field F]

theorem abelian_heights_eq_lem_2160 (W : WeierstrassCurve F) (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : SchemesCurvesStruct92 W) : schemesCurvesDef_452 W (σ * τ) T = schemesCurvesDef_452 W σ (schemesCurvesDef_452 W τ T) := by
  simp only [schemesCurvesDef_452]
  rw [Affine.Point.map_map]
  rfl

theorem abelian_heights_lt_lem_26 (W : WeierstrassCurve F) (T : SchemesCurvesStruct92 W) : schemesCurvesDef_452 W 1 T = T := by
  cases T <;> rfl

theorem artin_galois_eq_zero_of_prime_zmod_lem_2 {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by ext i; simp
  rw [this, map_zero]

theorem artin_galois_eq_zero_of_prime_lem_8 (h_eq_zero_hyp_4 : IsMatrixPrimeZmodNePred) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : IsAbelianHeightsExistsPred46 W p) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W (σ ^ p) T = T) :
    ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T := by
  obtain ⟨e, J, ⟨hinj, hsurj⟩, matrix_eq_zero_lem_168, hact⟩ := hN
  have hex : ∀ a, ∃ b, e b = schemesCurvesDef_452 W σ (e a) := fun a => by
    obtain ⟨b, hb⟩ := hsurj (schemesCurvesDef_452 W σ (e a))
      (by rw [← map_nsmul, artin_galois_eq_zero_of_prime_zmod_lem_2, map_zero])
    exact ⟨b, hb⟩
  choose φ hφ using hex
  have matrix_linear_le_lem_250 : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
  let h_step_hyp_54546 := (AddMonoidHom.mk' φ matrix_linear_le_lem_250).toZModLinearMap p
  let g : Matrix (Fin 2) (Fin 2) (ZMod p) := (LinearMap.toMatrix' h_step_hyp_54546)ᵀ
  have hg : ∀ a, a ᵥ* g = φ a := fun a => by
    simp only [g, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have abelianHeightsDef_556 : ∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ a, a ᵥ* M = a ᵥ* N) → M = N := by
    intro M N h
    have : Mᵀ = Nᵀ := Matrix.toLin'.injective (LinearMap.ext fun a => by
      simp only [Matrix.toLin'_apply, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, h])
    simpa using congrArg Matrix.transpose this
  obtain ⟨s, hs⟩ := hact σ
  have hcomm : g * J = J * g ∨ g * J = -(J * g) := by
    have key : ∀ a, a ᵥ* (J * g) = (s : ℤ) • (a ᵥ* (g * J)) := fun a => by
      apply hinj
      rw [← Matrix.vecMul_vecMul, hg, hφ, hs a (φ a) (hφ a).symm, ← Matrix.vecMul_vecMul, hg,
        map_zsmul]
    rcases Int.units_eq_one_or s with rfl | rfl
    · left; exact (abelianHeightsDef_556 _ _ fun a => by simpa using key a).symm
    · right
      have : J * g = -(g * J) := abelianHeightsDef_556 _ _ fun a => by simpa [Matrix.vecMul_neg] using key a
      rw [this, neg_neg]
  have h_step_hyp_28920 : ∀ k a, e (φ^[k] a) = schemesCurvesDef_452 W (σ ^ k) (e a) ∧ a ᵥ* g ^ k = φ^[k] a := by
    intro k
    induction k with
    | zero => intro a; simp [abelian_heights_lt_lem_26]
    | succ k ih =>
      intro a
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hφ, (ih a).1, ← abelian_heights_eq_lem_2160, ← pow_succ']
      · rw [pow_succ, ← Matrix.vecMul_vecMul, (ih a).2, hg, Function.iterate_succ_apply']
  have hgp : g ^ p = 1 := abelianHeightsDef_556 _ _ fun a => by
    rw [(h_step_hyp_28920 p a).2, Matrix.vecMul_one]
    exact hinj (by rw [(h_step_hyp_28920 p a).1, hσ _ (artin_galois_eq_zero_of_prime_zmod_lem_2 e a)])
  have hg1 := h_eq_zero_hyp_4 p hp2 J g matrix_eq_zero_lem_168 hcomm hgp
  intro T hT
  obtain ⟨a, rfl⟩ := hsurj T hT
  rw [← hφ, ← hg, hg1, Matrix.vecMul_one]

theorem finrank_dvd_of_galois_prime_lem (h_eq_zero_hyp_4 : IsMatrixPrimeZmodNePred) {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hN : IsAbelianHeightsExistsPred46 W p) (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ ∈ L.fixingSubgroup ↔ ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T) :
    ¬ p ∣ Module.finrank F L := by
  intro hdvd
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card p hdvd
  let σ := τ.liftNormal (AlgebraicClosure F)
  have h_step_hyp_32424 : ∀ x : L, σ (x : AlgebraicClosure F) = ((τ x : L) : AlgebraicClosure F) :=
    fun x => AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) x
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k (x : L), (σ ^ k) (x : AlgebraicClosure F) = ((τ ^ k) x : AlgebraicClosure F) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, h_step_hyp_32424, ih, pow_succ, AlgEquiv.mul_apply]
  have h_le_hyp_3124 : σ ^ p ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [deriv_coeff_nat_deg_le_lem_6 p ⟨x, hx⟩, ← hτ, pow_orderOf_eq_one]
    rfl
  have hσ : σ ∈ L.fixingSubgroup := (hfix σ).2 (artin_galois_eq_zero_of_prime_lem_8 h_eq_zero_hyp_4 hp2 hN σ ((hfix _).1 h_le_hyp_3124))
  have hτ1 : τ = 1 := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [← h_step_hyp_32424]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x x.2
  rw [hτ1, orderOf_one] at hτ
  exact (Fact.out : p.Prime).one_lt.ne hτ

end Action

section Transfer

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] (W : WeierstrassCurve F)

theorem artin_galois_eq_lem_6400 : (W.baseChange K).map (algebraMap K M) = W.baseChange M :=
  WeierstrassCurve.map_baseChange W (IsScalarTower.toAlgHom F K M)

theorem abelian_heights_prop_lem_212 (Q : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) Q).xRep 0 =
      algebraMap K M (Q.xRep 0) := by
  cases Q with
  | zero => exact (map_one (algebraMap K M)).symm
  | some x y h => simp [Affine.Point.map_some]

theorem core_arithmetic_eq_zero_lem_918 (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    algebraMap K M (abelianHeightsDef_502 (W.baseChange K) p P) =
      abelianHeightsDef_502 (W.baseChange M) p
        (Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F K M) P) := by
  have hb₂ : (W.baseChange M).b₂ = algebraMap K M (W.baseChange K).b₂ := by
    rw [← artin_galois_eq_lem_6400 (K := K), map_b₂]
  have h_ne_zero_hyp_388 : (W.baseChange M).b₄ = algebraMap K M (W.baseChange K).b₄ := by
    rw [← artin_galois_eq_lem_6400 (K := K), map_b₄]
  have h_eq_hyp_7738 : (W.baseChange M).b₆ = algebraMap K M (W.baseChange K).b₆ := by
    rw [← artin_galois_eq_lem_6400 (K := K), map_b₆]
  have hΔ : (W.baseChange M).Δ = algebraMap K M (W.baseChange K).Δ := by
    rw [← artin_galois_eq_lem_6400 (K := K), map_Δ]
  simp only [abelianHeightsDef_502, twoCubic, map_div₀, map_pow, map_prod, map_add, map_mul, map_ofNat,
    ← map_nsmul, abelian_heights_prop_lem_212, hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738, hΔ]

end Transfer

theorem artin_galois_prop_lem_1420 {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {p : ℕ}
    (L : IntermediateField F (AlgebraicClosure F))
    (hfix : ∀ σ ∈ L.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T)
    (T : SchemesCurvesStruct92 W) (hT : p • T = 0) : ∃ P : (W.baseChange L).toAffine.Point,
      Affine.Point.map (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F)) P = T := by
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact hz
    have hxy : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ => by
      have := hfix σ hσ _ hT
      simp only [schemesCurvesDef_452, Affine.Point.map_some, Affine.Point.some.injEq] at this
      exact this
    let x' : L := ⟨x, hmem x fun σ hσ => (hxy σ hσ).1⟩
    let y' : L := ⟨y, hmem y fun σ hσ => (hxy σ hσ).2⟩
    have hns : (W.baseChange L).toAffine.Nonsingular x' y' :=
      (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom F L (AlgebraicClosure F)).injective
        x' y').mp h
    exact ⟨.some x' y' hns, rfl⟩

end ArtinGaloisActionNs

open Corollaries AbcStatement IsDedekindDomain NumberField WeierstrassCurve ArtinGaloisActionNs
open scoped Classical

theorem prime_eq_lem_250 : ArtinGaloisActionNs := by
  intro h_le_hyp_10214 h_step_hyp_44922 h_mem_hyp_3206 h_eq_zero_hyp_4 F _ _ W p hΔ hp h_le_hyp_12504 hN w hwp hj
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨e, he, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_44922 F W p hΔ hp3
  obtain ⟨L, _, _, hfix⟩ := h_mem_hyp_3206 F W p hΔ hp3
  have : NumberField L := NumberField.of_module_finite F L
  have h_dvd_hyp_104 := finrank_dvd_of_galois_prime_lem h_eq_zero_hyp_4 (by omega) hN L hfix
  obtain ⟨w', E, hE, h_step_hyp_30152⟩ := val_lt_of_prime_spectrum_lem_4 (K := L) w
  have h_step_hyp_4904 : E ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (zero_dvd_iff.1 hE)
  have h_step_hyp_49208 : ¬ p ∣ E := fun h => h_dvd_hyp_104 (h.trans hE)
  choose P hP using fun v : Fin 2 → ZMod p =>
    artin_galois_prop_lem_1420 L (fun σ hσ => (hfix σ).1 hσ) (e v) (artin_galois_eq_zero_of_prime_zmod_lem_2 e v)
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_lt_hyp_4 : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
    simp only [jInv, WeierstrassCurve.baseChange, map_c₄, map_Δ, map_div₀, map_pow]
  have h_ne_zero_hyp_1716 : ∀ v, v ≠ 0 → addOrderOf (P v) = p := by
    intro v core_arithmetic_eq_lem_15176
    rw [← addOrderOf_injective _ (Affine.Point.map_injective
      (W' := W) (IsScalarTower.toAlgHom F L (AlgebraicClosure F))) (P v), hP v]
    refine addOrderOf_eq_prime (artin_galois_eq_zero_of_prime_zmod_lem_2 e v) fun h0 => core_arithmetic_eq_lem_15176 (he.1 ?_)
    rw [h0, map_zero]
  set S := Finset.univ.erase (0 : Fin 2 → ZMod p) with h_step_hyp_43226
  have hr0 : ∀ v ∈ S, abelianHeightsDef_502 (W.baseChange L) p (P v) ≠ 0 := fun v core_arithmetic_eq_lem_15176 =>
    (h_le_hyp_10214 L (W.baseChange L) p (P v) h_witt_ne_zero_hyp hp hp3
      (by convert h_ne_zero_hyp_1716 v (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176))).1
  have h_prod_mem_hyp_42 : algebraMap F L ((p : F) ^ (12 * (p - 1))) *
      ∏ v ∈ S, abelianHeightsDef_502 (W.baseChange L) p (P v) = 1 := by
    apply (algebraMap L (AlgebraicClosure F)).injective
    rw [map_mul, map_prod, map_one, ← IsScalarTower.algebraMap_apply, map_pow, map_natCast, ← mvpoly_poly_tot_deg_le_lem_206]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [core_arithmetic_eq_zero_lem_918 W p (P v), ← hP v]
    congr!
  have hsum : ∑ v ∈ S, valPrimeSpectrumDef_6 w' (abelianHeightsDef_502 (W.baseChange L) p (P v)) = 0 := by
    have h := congrArg (valPrimeSpectrumDef_6 w') h_prod_mem_hyp_42
    rw [abelian_heights_eq_lem_828 _ ((map_ne_zero _).2 (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (Finset.prod_ne_zero_iff.2 hr0), sum_prod_mem_lem_44 _ _ _ hr0, h_step_hyp_30152,
      artin_galois_eq_zero_of_val_lem w hwp, mul_zero, zero_add, combinatorics_graph_eq_zero_of_prime_spectrum_lem] at h
    exact h
  have h_val_le_hyp_8 : valPrimeSpectrumDef_6 w' (jInv (W.baseChange L)) = E * valPrimeSpectrumDef_6 w (jInv W) := by rw [h_lt_hyp_4, h_step_hyp_30152]
  have hneg : E * valPrimeSpectrumDef_6 w (jInv W) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero h_step_hyp_4904) hj
  by_contra h_step_hyp_42086
  have core_arithmetic_eq_lem_7230 : ∀ v ∈ S, valPrimeSpectrumDef_6 w' (abelianHeightsDef_502 (W.baseChange L) p (P v)) ≤
      ((p : ℤ) - 1) * (E * valPrimeSpectrumDef_6 w (jInv W)) := by
    intro v core_arithmetic_eq_lem_15176
    have hloc := ((h_le_hyp_10214 L (W.baseChange L) p (P v) h_witt_ne_zero_hyp hp hp3
      (by convert h_ne_zero_hyp_1716 v (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176))).2 w').2 (by rw [h_val_le_hyp_8]; exact hneg)
    rw [h_val_le_hyp_8] at hloc
    rcases hloc with h | h
    · exact h
    · exfalso
      apply h_step_hyp_42086
      have hdvd : (p : ℤ) ∣ ((p : ℤ) - 1) * ((E : ℤ) * valPrimeSpectrumDef_6 w (jInv W)) :=
        ⟨-valPrimeSpectrumDef_6 w' (abelianHeightsDef_502 (W.baseChange L) p (P v)), by linarith⟩
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have h2 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (p : ℤ)) h1
        have := Int.eq_one_of_dvd_one (by positivity) h2
        omega
      · rcases hpr.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Int.natCast_dvd_natCast.mp h2) h_step_hyp_49208
        · exact h2
  have hle := Finset.sum_le_sum core_arithmetic_eq_lem_7230
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hS : (0 : ℤ) < S.card := by
    have : Pi.single 0 1 ∈ S := by simp [h_step_hyp_43226]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast h_le_hyp_12504
    linarith
  nlinarith [mul_neg_of_pos_of_neg hp1 hneg]

end Arithmetic2.Variants.MatrixLinearNs12
