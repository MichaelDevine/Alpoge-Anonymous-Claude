module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain
open scoped Pointwise

theorem card_ncard_mem_lem {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X)
    (Y : Set X) (hY : Y.Finite) (h_step_hyp_23804 : Y ⊆ MulAction.orbit G x) :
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
  obtain ⟨g₀, rfl⟩ := h_step_hyp_23804 hy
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

theorem ideal_val_iff_lem_16 {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (τ : F →+* L) (w : CoreArithmeticInjNs2 L) (P : CoreArithmeticInjNs2 F) :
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
    have coeff_ne_zero_of_val_lem : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    rw [← he]
    constructor
    · intro hy
      exact pow_lt_one₀ zero_le hy coeff_ne_zero_of_val_lem
    · intro hy
      by_contra hc
      exact not_le.mpr hy (one_le_pow₀ (not_lt.mp hc))

theorem artin_galois_eq_of_ideal_lem_82 {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) = (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

def primeSpectrumIdealPrimeDef_2 (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

theorem ideal_prop_of_prime_lem_6 {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime) (v : CoreArithmeticInjNs2 K)
    (core_arithmetic_eq_lem_15176 : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (primeSpectrumIdealPrimeDef_2 q hq).asIdeal := by
  refine ⟨((primeSpectrumIdealPrimeDef_2 q hq).isPrime.isMaximal (primeSpectrumIdealPrimeDef_2 q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rw [primeSpectrumIdealPrimeDef_2, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact core_arithmetic_eq_lem_15176

theorem artin_galois_eq_lem_3298 : GaloisIdealNormIdealStruct := by
  intro L F _ _ _ _ _ σ w q P hw h_ideal_hyp_104
  obtain ⟨hq, hqw⟩ := hw
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := primeSpectrumIdealPrimeDef_2 q hq with core_arithmetic_eq_lem_15176
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hwv : w.asIdeal.LiesOver v.asIdeal := ideal_prop_of_prime_lem_6 q hq w hqw
  have h_step_hyp_25710 : P.asIdeal.LiesOver v.asIdeal := ideal_prop_of_prime_lem_6 q hq P h_ideal_hyp_104
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have h_ideal_mem_hyp_12 : w.asIdeal ∈ X := ⟨inferInstance, hwv⟩
  have h_step_hyp_46366 : ∀ g : G, g • w.asIdeal ∈ X := fun g => ⟨inferInstance, inferInstance⟩
  have h_card_hyp_132 : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (ideal_val_iff_lem_16 ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [artin_galois_eq_of_ideal_lem_82, Equiv.inv_apply]
    have := (h_step_hyp_46366 g⁻¹).1
    constructor
    · intro h
      exact ⟨inferInstance, ⟨h.symm⟩⟩
    · rintro ⟨_, h⟩
      exact h.over.symm
  have h_le_hyp_14208 : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
    exact ⟨g, hg⟩
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have h_ideal_ncard_eq_hyp_2 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have h_ideal_ncard_eq_hyp := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have h_ne_zero_hyp_1506 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h_ne_zero_hyp_280 : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
  have h_le_hyp_13642 : X.ncard ≠ 0 := fun h => h_ne_zero_hyp_1506 (by rw [← h_ideal_ncard_eq_hyp_2, h, zero_mul])
  have h_step_hyp_32994 : Y.ncard ≠ 0 := fun h => h_ne_zero_hyp_280 (by rw [← h_ideal_ncard_eq_hyp, h, zero_mul])
  have h_fin_place_prod_eq_hyp_2 : X.Finite := Set.finite_of_ncard_ne_zero h_le_hyp_13642
  have h_finite_hyp_36 : Y.Finite := Set.finite_of_ncard_ne_zero h_step_hyp_32994
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← card_ncard_mem_lem w.asIdeal X h_fin_place_prod_eq_hyp_2 h_le_hyp_14208]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv h_step_hyp_46366)).symm
  have h_ideal_eq_hyp_24 := card_ncard_mem_lem w.asIdeal Y h_finite_hyp_36 (hYX.trans h_le_hyp_14208)
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero h_step_hyp_32994
  obtain ⟨_, _⟩ := hQ
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have heX := Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G
  have hfX := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G
  have h_ideal_eq_hyp_48 := Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L)
  have h_step_hyp_53186 := Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)
  have h_ideal_eq_hyp_18 := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have h_prime_spectrum_val_lt_hyp := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have h_eq_hyp_1326 : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_le_hyp_13642)
      rw [← hGX, h_ideal_ncard_eq_hyp_2]
    rw [h_ideal_eq_hyp_24, hS, heX, hfX, h_ideal_eq_hyp_18, h_prime_spectrum_val_lt_hyp, ← hGH, ← h_ideal_ncard_eq_hyp, h_ideal_eq_hyp_48, h_step_hyp_53186]
    ring
  have h_step_hyp_30152 : nat_deg_exists_lem P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [nat_deg_exists_lem, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [core_arithmetic_eq_lem_15176, primeSpectrumIdealPrimeDef_2]
  rw [h_card_hyp_132, h_step_hyp_30152, hnorm, Real.log_pow]
  have h_ideal_finrank_mem_hyp : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast h_eq_hyp_1326
  push_cast
  linear_combination Real.log q * h_ideal_finrank_mem_hyp

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
