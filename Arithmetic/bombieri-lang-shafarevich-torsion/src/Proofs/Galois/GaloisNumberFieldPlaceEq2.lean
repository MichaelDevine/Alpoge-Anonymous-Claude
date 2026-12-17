module
public import Proofs.Galois.GaloisNumberFieldMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain
open scoped Pointwise

theorem card_eq_lem_43 {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X)
    (Y : Set X) (hY : Y.Finite) (h_step_21084 : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset) (by
      intro g hg
      simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := h_step_21084 hy
  refine Finset.card_nbij' (fun g => g₀⁻¹ * g) (fun h => g₀ * h) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩
  · intro g _
    simp
  · intro h _
    simp

theorem number_field_comap_iff_of_ring_hom_lem {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (τ : F →+* L) (w : aux_sym_7730 L) (P : aux_sym_7730 F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  constructor
  · intro h
    ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · intro h y
    let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have he : P.valuation F y ^ P.asIdeal.ramificationIdx' w.asIdeal = w.valuation L (τ y) :=
      HeightOneSpectrum.valuation_liesOver L P w y
    have aux_sym_8036 : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    rw [← he]
    constructor
    · intro hy
      exact pow_lt_one₀ zero_le hy aux_sym_8036
    · intro hy
      by_contra hc
      exact not_le.mpr hy (one_le_pow₀ (not_lt.mp hc))

theorem number_field_ring_hom_of_ideal_lem {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) = (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

def idealPrimeDef (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

theorem of_number_field_prime_lem {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime) (v : aux_sym_7730 K)
    (aux_sym_6589 : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (idealPrimeDef q hq).asIdeal := by
  refine ⟨((idealPrimeDef q hq).isPrime.isMaximal (idealPrimeDef q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rw [idealPrimeDef, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact aux_sym_6589

theorem aux_lem_10732 : galoisNumberFieldFinrankDef_4 := by
  intro L F _ _ _ _ _ σ w q P hw h_step_38416
  obtain ⟨hq, hqw⟩ := hw
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := idealPrimeDef q hq with aux_sym_6589
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hwv : w.asIdeal.LiesOver v.asIdeal := of_number_field_prime_lem q hq w hqw
  have h_step_22719 : P.asIdeal.LiesOver v.asIdeal := of_number_field_prime_lem q hq P h_step_38416
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have h_step_9326 : w.asIdeal ∈ X := ⟨inferInstance, hwv⟩
  have h_step_40951 : ∀ g : G, g • w.asIdeal ∈ X := fun g => ⟨inferInstance, inferInstance⟩
  have h_step_40890 : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (number_field_comap_iff_of_ring_hom_lem ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [number_field_ring_hom_of_ideal_lem, Equiv.inv_apply]
    have := (h_step_40951 g⁻¹).1
    constructor
    · intro h
      exact ⟨inferInstance, ⟨h.symm⟩⟩
    · rintro ⟨_, h⟩
      exact h.over.symm
  have h_step_51372 : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
    exact ⟨g, hg⟩
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have h_step_39872 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have h_step_35924 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have h_step_41509 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h_step_8519 : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
  have h_step_49382 : X.ncard ≠ 0 := fun h => h_step_41509 (by rw [← h_step_39872, h, zero_mul])
  have h_step_29079 : Y.ncard ≠ 0 := fun h => h_step_8519 (by rw [← h_step_35924, h, zero_mul])
  have h_step_35875 : X.Finite := Set.finite_of_ncard_ne_zero h_step_49382
  have h_step_10042 : Y.Finite := Set.finite_of_ncard_ne_zero h_step_29079
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← card_eq_lem_43 w.asIdeal X h_step_35875 h_step_51372]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv h_step_40951)).symm
  have h_step_21492 := card_eq_lem_43 w.asIdeal Y h_step_10042 (hYX.trans h_step_51372)
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero h_step_29079
  obtain ⟨_, _⟩ := hQ
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have heX := Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G
  have hfX := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G
  have h_step_52113 := Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L)
  have h_step_47080 := Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)
  have h_step_14050 := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have h_step_48527 := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have h_step_7688 : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_step_49382)
      rw [← hGX, h_step_39872]
    rw [h_step_21492, hS, heX, hfX, h_step_14050, h_step_48527, ← hGH, ← h_step_35924, h_step_52113, h_step_47080]
    ring
  have h_step_26621 : aux_sym_61 P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [aux_sym_61, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [aux_sym_6589, idealPrimeDef]
  rw [h_step_40890, h_step_26621, hnorm, Real.log_pow]
  have h_step_1934 : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast h_step_7688
  push_cast
  linear_combination Real.log q * h_step_1934

end aux_sym_5167.aux_sym_10678.AuxNs6472
