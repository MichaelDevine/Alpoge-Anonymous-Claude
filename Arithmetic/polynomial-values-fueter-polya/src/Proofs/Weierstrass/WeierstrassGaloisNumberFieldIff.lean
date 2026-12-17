module
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomDefs
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldPolyLe
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankEq2
public import Proofs.General.AuxLemmas1063

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma iff_of_number_field_lem {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) : w.valuation K x ≤ 1 ↔ 0 ≤ aux_sym_7900 w x := by
  by_cases hx : x = 0
  · simp [hx, aux_sym_7900]
  have h0 : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [aux_sym_7900, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma of_coprime_lem_12 {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p n : ℕ}
    (hcop : Nat.Coprime n p) (hp : (p : R) ∈ I) : (n : R) ∉ I := by
  intro hn
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (n : ℤ) p)
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h := congrArg (Int.cast : ℤ → R) hab
  push_cast at h
  rw [← h]
  exact I.add_mem (I.mul_mem_left _ hn) (I.mul_mem_left _ hp)

private lemma aux_eq_lem_9859 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) :
    w.valuation K (n : K) = 1 := by
  have h := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := w)).2 hn
  rwa [map_natCast] at h

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Classical in
theorem weierstrass_zmod_exists_of_galois_lem [IsGalois F L] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (v : HeightOneSpectrum (𝓞 F)) (h_step_40064 : (p : 𝓞 F) ∈ v.asIdeal)
    (hj : v.valuation F (aux_sym_4971 W) ≤ 1) (u : L) (hu : u ^ 12 = algebraMap F L W.Δ)
    (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective eL)
    (hs : ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
      ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a))
    (ρ : Option (ZMod p) → F)
    (hρ : ∀ c, algebraMap F L (ρ c) = weierstrassFinsetProdDef (W.baseChange L) p (eL (zmodOptionDef_5 p c)))
    (hsum : ∑ c, aux_sym_7900 v (ρ c) = -12 * aux_sym_7900 v (p : F)) :
    ∃ (P : HeightOneSpectrum (𝓞 L)) (W' : WeierstrassCurve L)
      (e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point), WeierstrassNumberFieldAlgHomStruct p v P u W' e' ρ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨P, h_step_22719⟩ := alg_hom_comap_eq_lem_7 (L := L) v
  have h_step_26621 := alg_hom_card_eq_of_galois_lem v P h_step_22719
  have hmem : ∀ n : ℕ, (n : 𝓞 L) ∈ P.asIdeal → (n : 𝓞 F) ∈ v.asIdeal := by
    intro n hn
    rw [← h_step_22719, Ideal.mem_comap, map_natCast]
    exact hn
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := by
    have h : (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) := h_step_22719 ▸ h_step_40064
    rwa [Ideal.mem_comap, map_natCast] at h
  have hcard : (0 : ℤ) < Nat.card (aux_sym_6768 F P) := by
    have h1 := (finrank_le_of_number_field_prime_lem P hpp hpP).1
    rw [← map_natCast (algebraMap F L), h_step_26621] at h1
    rcases Nat.eq_zero_or_pos (Nat.card (aux_sym_6768 F P)) with h | h
    · rw [h] at h1
      simp at h1
    · exact_mod_cast h
  have aux_sym_1515 : ∀ r : F, P.valuation L (algebraMap F L r) ≤ 1 ↔ v.valuation F r ≤ 1 := by
    intro r
    rw [iff_of_number_field_lem, iff_of_number_field_lem, h_step_26621,
      mul_nonneg_iff_of_pos_left hcard]
  have hunit : ∀ n : ℕ, n.Prime → n < p → P.valuation L (n : L) = 1 := by
    intro n hn hnp
    refine aux_eq_lem_9859 P fun h => ?_
    exact of_coprime_lem_12 v.asIdeal v.isPrime.ne_top
      ((Nat.coprime_primes hn hpp).2 (by omega)) h_step_40064 (hmem n h)
  have h2 : P.valuation L (2 : L) = 1 := by
    simpa using hunit 2 Nat.prime_two (by omega)
  have h3 : P.valuation L (3 : L) = 1 := by
    simpa using hunit 3 Nat.prime_three (by omega)
  have aux_sym_10106 : aux_sym_7900 P (6 : L) = 0 := by
    have h : P.valuation L (6 : L) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
    simp [aux_sym_7900, h]
  have h_step_316 : aux_sym_4971 (W.baseChange L) = algebraMap F L (aux_sym_4971 W) := by
    simp [aux_sym_4971, baseChange, map_c₄, map_Δ]
  have h_step_39509 : (W.baseChange L).Δ = algebraMap F L W.Δ := by
    simp [baseChange, map_Δ]
  have h_step_24329 : (W.baseChange L).Δ ≠ 0 := by
    rw [h_step_39509]
    exact (map_ne_zero _).2 hΔ
  have h_step_2478 : P.valuation L (aux_sym_4971 (W.baseChange L)) ≤ 1 := by
    rw [h_step_316, aux_sym_1515]
    exact hj
  obtain ⟨W', φ, h_step_52168, hx, hiso⟩ := weierstrass_prime_ne_zero_of_valuation_lem (P.valuation L) (W.baseChange L)
    h_step_24329 u (hu.trans h_step_39509.symm) h_step_2478 h2 h3
  let e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point := φ.symm.toAddMonoidHom.comp eL
  have aux_sym_7719 : Function.Injective e' := φ.symm.injective.comp he
  have hg : ∀ c, zmodOptionDef_5 p c ≠ 0 := by
    intro c h
    cases c with
    | none =>
      have h1 := congrFun h 1
      simp [zmodOptionDef_5] at h1
    | some t =>
      have h0 := congrFun h 0
      simp [zmodOptionDef_5] at h0
  have horder : ∀ {A : Type} [AddCommGroup A] (f : (Fin 2 → ZMod p) →+ A),
      Function.Injective f → ∀ a, a ≠ 0 → addOrderOf (f a) = p := by
    intro A _ f hf a ha
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul,
        map_zero]
    · exact fun h => ha (hf (h.trans (map_zero f).symm))
  have h_step_28292 : ∀ c, algebraMap F L (ρ c) = weierstrassFinsetProdDef W' p (e' (zmodOptionDef_5 p c)) := by
    intro c
    rw [hρ c, ← hiso p (e' (zmodOptionDef_5 p c)) hpp (by omega) (horder e' aux_sym_7719 _ (hg c))]
    simp [e']
  refine ⟨P, W', e', ?_⟩
  refine
    { aux_sym_10850 := hp
      good := h_step_52168
      injective := aux_sym_7719
      aux_sym_1832 := h_step_26621
      ratio := h_step_28292
      sum_fld := hsum
      aux_sym_10210 := ?_
      aux_sym_1394 := ?_
      scalar := ?_
      card_le := alg_hom_card_le_lem_10 P u (by norm_num) ⟨W.Δ, hu⟩ }
  · intro c
    have hloc := ((aux_lem_31304 L (W.baseChange L) p (eL (zmodOptionDef_5 p c)) h_step_24329 hpp (by omega)
      (horder eL he _ (hg c))).2 P).1 ((iff_of_number_field_lem P _).1 h_step_2478)
    rw [aux_sym_10106, mul_zero, ← hρ c, h_step_26621] at hloc
    by_contra aux_sym_8036
    have hpos := mul_pos hcard (not_le.1 aux_sym_8036)
    omega
  · have h1 := (finrank_le_of_number_field_prime_lem v hpp h_step_40064).1
    omega
  · intro σ _ h_step_46868
    obtain ⟨c, hc0, hc⟩ := hs σ
    refine ⟨c, hc0, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [e']
    have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
    have hT : eL a ≠ 0 := fun h => ha (he (h.trans (map_zero eL).symm))
    have hT' : eL (c • a) ≠ 0 := fun h => hca (he (h.trans (map_zero eL).symm))
    have h_step_38859 : σ ((eL a).xRep 0) = (eL (c • a)).xRep 0 := by
      rw [← hc a]
      generalize eL a = T
      cases T with
      | zero => exact map_one σ
      | some x y h => rfl
    change σ ((φ.symm (eL a)).xRep 0) = (φ.symm (eL (c • a))).xRep 0
    rw [hx _ hT, hx _ hT', map_div₀, map_add, map_mul, map_mul, map_pow, h_step_46868, h_step_38859]
    simp only [baseChange, map_b₂, AlgEquiv.commutes]
    rw [map_ofNat σ 36, map_ofNat σ 3]

end AuxNs3019
