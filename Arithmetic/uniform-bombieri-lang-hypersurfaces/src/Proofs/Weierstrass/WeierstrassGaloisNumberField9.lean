module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4
public import Proofs.MvPolynomial.MvpolyPolyMatrix108
public import Proofs.MvPolynomial.MvpolyPolyMatrix111
public import Proofs.NumberField.NumberFieldValuationMvpolyEq4
public import Proofs.MvPolynomial.MvpolyPolyMatrixLe8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLt
public import Proofs.NumberField.NumberFieldValuationIdealLt2
public import Proofs.General.AuxLeLemmas91

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma of_prime_complex_lem_5 {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ aux_sym_540 p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : aux_sym_540 p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma mem_of_ring_hom_prime_lem_3 {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ aux_sym_540 p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have aux_sym_5406 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one aux_sym_5406
  have hle : aux_sym_540 p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma poly_coeff_of_mvpoly_lem_16 {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (aux_sym_2075 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyRingHomDef_7 f Q x₀).coeff i)
    (hy : (polyFinsetCoeffDef_4 (mvpolyPolyRingHomDef_7 f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyRingHomDef_7 (σ.comp f) Q (σ x₀)).coeff i) ∧
      (polyFinsetCoeffDef_4 (mvpolyPolyRingHomDef_7 (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have aux_sym_5060 : (mvpolyPolyRingHomDef_7 f Q x₀).map (mapRingHom σ) = mvpolyPolyRingHomDef_7 (σ.comp f) Q (σ x₀) := by
    unfold mvpolyPolyRingHomDef_7
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← aux_sym_5060, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (aux_sym_2075 i)
  · rw [← aux_sym_5060, ← eq_of_poly_ring_hom_lem_46]
    exact hy.map

private lemma aux_sym_2026 {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := aux_le_lem_10407 hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have aux_sym_7719 : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem ring_hom_alg_hom_le_of_weierstrass_lem {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = aux_sym_10519 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = zmodComplexDef_17 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_step_13970 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : aux_decl_720 L M W p κ ζ) (h_step_24634 : aux_sym_4971 W = j 0) (γ₀ : SL(2, ℤ)) (h_step_13602 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_step_828 : ∀ c : ℕ, c = 0 ∨ c = 1728 → subfieldZmodComplexDef κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_step_2868 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 (τ 1)) ^ e * H z)
    (h_step_39651 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_step_22640 : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (aux_sym_5944 : ∀ w ∈ Z, aux_sym_7900 w (6 * p : L) = 0 ∧ 0 ≤ aux_sym_7900 w (j 0) ∧ 0 < g w ∧ g w ≤ aux_sym_7900 w (j 0 - j 1) ∧
             (∀ c : L, c = 0 ∨ c = 1728 → 0 < aux_sym_7900 w (j 0 - c) → g w ≤ aux_sym_7900 w (j 0 - c)) ∧
             ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
               ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), auxDef_1744 p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if algHomComapDef_4 w' w then g w * auxDef_3039 (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun h_step_13970 x)
  have hE : ∀ x ∈ aux_sym_540 p, x ∈ κ'.fieldRange :=
    mem_of_ring_hom_prime_lem_3 κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, aux_sym_8921, hφ⟩ := AuxNs1031.mvpoly_poly_le_of_prime_lem hR
  obtain ⟨φ₀, -, hφ₀, h_step_20215⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (aux_sym_540 p).subtype
      ![aux_sym_10519 z₁, aux_sym_10519 z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := h_step_20215 z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : aux_sym_10519 (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h_step_30919 : aux_sym_10519 (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      aux_sym_10519 (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have h_step_45991 : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have h_step_42386 : (⟨H (τ 1), h_step_45991⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨aux_sym_2075, aux_sym_5102⟩ := poly_coeff_of_mvpoly_lem_14 hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 h_step_30919 e hle
    H hH.continuousAt h_step_2868 κ'.fieldRange hE _ _ (hx 0) (hx 1) h_step_45991
  rw [h_step_42386] at aux_sym_5102
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨h_step_37375, h_step_47028⟩ := poly_coeff_of_mvpoly_lem_16 κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (ringHomSubfieldPrimeDef p κ'.fieldRange hE) Q _ _ _ e aux_sym_2075 aux_sym_5102
    rw [hsymm, hsymm] at h_step_37375
    rw [hsymm, hsymm, hsymm] at h_step_47028
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (ringHomSubfieldPrimeDef p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (ringHomSubfieldPrimeDef p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (ringHomSubfieldPrimeDef p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact of_prime_complex_lem_5 x.2
    have hbase := le_of_number_field_mvpoly_lem_5 w' _ hθ Q hQ A p aux_sym_8921 _ _ e h_step_37375 ρ
      h_step_47028
    unfold auxDef_1744
    by_cases hex : ∃ w ∈ Z, algHomComapDef_4 w' w
    · obtain ⟨w, h_step_22276, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if algHomComapDef_4 w' v then g v * (auxDef_3039 (F := L) w' : ℝ)
          else 0) = g w * auxDef_3039 (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have aux_sym_6589 : ¬ algHomComapDef_4 w' v := fun aux_sym_6589 => hvw (HeightOneSpectrum.ext (aux_sym_6589.symm.trans hw'))
          simp [aux_sym_6589]
        · intro h
          exact absurd h_step_22276 h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : algHomComapDef_4 w' w'' := rfl
      have h₂ : algHomComapDef_4 w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := le_of_weierstrass_galois_lem_3 ι hp τ j ξ hτ hζ h_step_13970 hΔ P h_step_24634 γ₀ h_step_13602 κ' hκ' h_step_828 hR ψ hψ e
        hle H hH h_step_2868 ρ hρ h_step_22640 w w'' w' h₁ h₂ (g w) (aux_sym_5944 w h_step_22276)
      have he : e ≤ 10 ^ 8 * N := h_step_39651.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have h_step_9445 := aux_sym_2026 (E := auxDef_3039 (F := M) w' * auxDef_3039 (F := L) w'')
        hp he (aux_sym_5944 w h_step_22276).2.2.1
      have hpb : auxDef_9287 p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold auxDef_9287
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, eq_of_number_field_lem_53 w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if algHomComapDef_4 w' v then g v * (auxDef_3039 (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v aux_sym_6589 => by
          simp [show ¬ algHomComapDef_4 w' v from fun h => hex ⟨v, aux_sym_6589, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := norm_log_le_of_mvpoly_lem hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e aux_sym_2075 aux_sym_5102
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end AuxNs3019.AuxNs273
