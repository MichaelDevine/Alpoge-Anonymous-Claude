module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart40
public import Proofs.ArtinGalois.CorollariesPrimeSpectrumIdealPart2
public import Proofs.AbelianHeights.CorollariesCardLePrime
public import Proofs.AbelianHeights.CorollariesIdealNormIdealPart4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart45

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma val_iff_of_prime_spectrum_lem_30 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) : w.valuation K x ≤ 1 ↔ 0 ≤ valPrimeSpectrumDef_6 w x := by
  by_cases hx : x = 0
  · simp [hx, valPrimeSpectrumDef_6]
  have h0 : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [valPrimeSpectrumDef_6, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma ideal_eq_of_coprime_lem {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p n : ℕ}
    (hcop : Nat.Coprime n p) (hp : (p : R) ∈ I) : (n : R) ∉ I := by
  intro hn
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (n : ℤ) p)
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h := congrArg (Int.cast : ℤ → R) hab
  push_cast at h
  rw [← h]
  exact I.add_mem (I.mul_mem_left _ hn) (I.mul_mem_left _ hp)

private lemma val_eq_lem_284 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) :
    w.valuation K (n : K) = 1 := by
  have h := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := w)).2 hn
  rwa [map_natCast] at h

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Classical in
theorem abelian_heights_prop_of_prime_spectrum_galois_lem [IsGalois F L] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (v : HeightOneSpectrum (𝓞 F)) (h_step_hyp_45388 : (p : 𝓞 F) ∈ v.asIdeal)
    (hj : v.valuation F (jInv W) ≤ 1) (u : L) (hu : u ^ 12 = algebraMap F L W.Δ)
    (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective eL)
    (hs : ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
      ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a))
    (ρ : Option (ZMod p) → F)
    (hρ : ∀ c, algebraMap F L (ρ c) = abelianHeightsDef_502 (W.baseChange L) p (eL (IsAbsZmodPropPred12 p c)))
    (hsum : ∑ c, valPrimeSpectrumDef_6 v (ρ c) = -12 * valPrimeSpectrumDef_6 v (p : F)) :
    ∃ (P : HeightOneSpectrum (𝓞 L)) (W' : WeierstrassCurve L)
      (e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point), PrimeSpectrumPrimeStruct2 p v P u W' e' ρ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨P, h_step_hyp_25710⟩ := prime_spectrum_ideal_eq_lem_4 (L := L) v
  have h_step_hyp_30152 := card_eq_of_prime_spectrum_galois_lem v P h_step_hyp_25710
  have hmem : ∀ n : ℕ, (n : 𝓞 L) ∈ P.asIdeal → (n : 𝓞 F) ∈ v.asIdeal := by
    intro n hn
    rw [← h_step_hyp_25710, Ideal.mem_comap, map_natCast]
    exact hn
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := by
    have h : (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) := h_step_hyp_25710 ▸ h_step_hyp_45388
    rwa [Ideal.mem_comap, map_natCast] at h
  have hcard : (0 : ℤ) < Nat.card (primeSpectrumDef_48 F P) := by
    have h1 := (finrank_le_of_prime_spectrum_ideal_lem P hpp hpP).1
    rw [← map_natCast (algebraMap F L), h_step_hyp_30152] at h1
    rcases Nat.eq_zero_or_pos (Nat.card (primeSpectrumDef_48 F P)) with h | h
    · rw [h] at h1
      simp at h1
    · exact_mod_cast h
  have zmodDef_48 : ∀ r : F, P.valuation L (algebraMap F L r) ≤ 1 ↔ v.valuation F r ≤ 1 := by
    intro r
    rw [val_iff_of_prime_spectrum_lem_30, val_iff_of_prime_spectrum_lem_30, h_step_hyp_30152,
      mul_nonneg_iff_of_pos_left hcard]
  have hunit : ∀ n : ℕ, n.Prime → n < p → P.valuation L (n : L) = 1 := by
    intro n hn hnp
    refine val_eq_lem_284 P fun h => ?_
    exact ideal_eq_of_coprime_lem v.asIdeal v.isPrime.ne_top
      ((Nat.coprime_primes hn hpp).2 (by omega)) h_step_hyp_45388 (hmem n h)
  have h2 : P.valuation L (2 : L) = 1 := by
    simpa using hunit 2 Nat.prime_two (by omega)
  have h3 : P.valuation L (3 : L) = 1 := by
    simpa using hunit 3 Nat.prime_three (by omega)
  have core_arithmetic_eq_lem_23628 : valPrimeSpectrumDef_6 P (6 : L) = 0 := by
    have h : P.valuation L (6 : L) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
    simp [valPrimeSpectrumDef_6, h]
  have h_lt_hyp_4 : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
    simp [jInv, baseChange, map_c₄, map_Δ]
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ = algebraMap F L W.Δ := by
    simp [baseChange, map_Δ]
  have h_ne_zero_hyp_862 : (W.baseChange L).Δ ≠ 0 := by
    rw [h_witt_ne_zero_hyp]
    exact (map_ne_zero _).2 hΔ
  have h_step_hyp_2880 : P.valuation L (jInv (W.baseChange L)) ≤ 1 := by
    rw [h_lt_hyp_4, zmodDef_48]
    exact hj
  obtain ⟨W', φ, h_step_hyp_58940, hx, hiso⟩ := abelian_heights_exists_lem_92 (P.valuation L) (W.baseChange L)
    h_ne_zero_hyp_862 u (hu.trans h_witt_ne_zero_hyp.symm) h_step_hyp_2880 h2 h3
  let e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point := φ.symm.toAddMonoidHom.comp eL
  have matrix_linear_eq_zero_lem_1192 : Function.Injective e' := φ.symm.injective.comp he
  have hg : ∀ c, IsAbsZmodPropPred12 p c ≠ 0 := by
    intro c h
    cases c with
    | none =>
      have h1 := congrFun h 1
      simp [IsAbsZmodPropPred12] at h1
    | some t =>
      have h0 := congrFun h 0
      simp [IsAbsZmodPropPred12] at h0
  have horder : ∀ {A : Type} [AddCommGroup A] (f : (Fin 2 → ZMod p) →+ A),
      Function.Injective f → ∀ a, a ≠ 0 → addOrderOf (f a) = p := by
    intro A _ f hf a ha
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul,
        map_zero]
    · exact fun h => ha (hf (h.trans (map_zero f).symm))
  have h_eq_hyp_4880 : ∀ c, algebraMap F L (ρ c) = abelianHeightsDef_502 W' p (e' (IsAbsZmodPropPred12 p c)) := by
    intro c
    rw [hρ c, ← hiso p (e' (IsAbsZmodPropPred12 p c)) hpp (by omega) (horder e' matrix_linear_eq_zero_lem_1192 _ (hg c))]
    simp [e']
  refine ⟨P, W', e', ?_⟩
  refine
    { core_arithmetic_le_lem_6742 := hp
      good := h_step_hyp_58940
      injective := matrix_linear_eq_zero_lem_1192
      abelian_heights_eq_of_prime_spectrum_lem_6 := h_step_hyp_30152
      ratio := h_eq_hyp_4880
      sum_fld := hsum
      combinatorics_graph_ne_zero_of_nat_deg_lem := ?_
      abelian_heights_lt_of_prime_spectrum_val_lem_2 := ?_
      scalar := ?_
      card_le := card_le_of_prime_spectrum_lem P u (by norm_num) ⟨W.Δ, hu⟩ }
  · intro c
    have hloc := ((core_arithmetic_eq_lem_24190 L (W.baseChange L) p (eL (IsAbsZmodPropPred12 p c)) h_ne_zero_hyp_862 hpp (by omega)
      (horder eL he _ (hg c))).2 P).1 ((val_iff_of_prime_spectrum_lem_30 P _).1 h_step_hyp_2880)
    rw [core_arithmetic_eq_lem_23628, mul_zero, ← hρ c, h_step_hyp_30152] at hloc
    by_contra coeff_ne_zero_of_val_lem
    have hpos := mul_pos hcard (not_le.1 coeff_ne_zero_of_val_lem)
    omega
  · have h1 := (finrank_le_of_prime_spectrum_ideal_lem v hpp h_step_hyp_45388).1
    omega
  · intro σ _ h_step_hyp_52930
    obtain ⟨c, hc0, hc⟩ := hs σ
    refine ⟨c, hc0, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [e']
    have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
    have hT : eL a ≠ 0 := fun h => ha (he (h.trans (map_zero eL).symm))
    have hT' : eL (c • a) ≠ 0 := fun h => hca (he (h.trans (map_zero eL).symm))
    have h_step_hyp_43982 : σ ((eL a).xRep 0) = (eL (c • a)).xRep 0 := by
      rw [← hc a]
      generalize eL a = T
      cases T with
      | zero => exact map_one σ
      | some x y h => rfl
    change σ ((φ.symm (eL a)).xRep 0) = (φ.symm (eL (c • a))).xRep 0
    rw [hx _ hT, hx _ hT', map_div₀, map_add, map_mul, map_mul, map_pow, h_step_hyp_52930, h_step_hyp_43982]
    simp only [baseChange, map_b₂, AlgEquiv.commutes]
    rw [map_ofNat σ 36, map_ofNat σ 3]

end Corollaries
