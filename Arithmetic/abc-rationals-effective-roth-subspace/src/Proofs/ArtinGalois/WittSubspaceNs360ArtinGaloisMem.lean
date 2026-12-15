import Proofs.ArtinGalois.WittSubspaceNs940GaloisCardStruct

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360

open NumberField IsDedekindDomain

namespace ArtinGaloisNs2298

theorem artin_galois_mem_of_card_lem {G : Type*} [Group G] {I J : Subgroup G} {γ : G} (hγ : γ ∈ I)
    (hI : I ≤ Subgroup.zpowers γ) (hJI : J ≤ I) {k : ℕ} (hk : Nat.card I = k * Nat.card J)
    (matrix_eq_zero_lem_168 : Nat.card J ≠ 0) : γ ^ k ∈ J := by
  have hcard : Nat.card (J.subgroupOf I) = Nat.card J :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJI).toEquiv
  have hidx : (J.subgroupOf I).index = k := by
    have h := (J.subgroupOf I).card_mul_index
    rw [hcard, hk, mul_comm k] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero matrix_eq_zero_lem_168) h
  have hcomm : ∀ a b : I, a * b = b * a := by
    intro a b
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hI a.2)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hI b.2)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, add_comm]
  have : (J.subgroupOf I).Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have h := Subgroup.pow_index_mem (J.subgroupOf I) (⟨γ, hγ⟩ : I)
  rw [hidx, Subgroup.mem_subgroupOf] at h
  simpa using h

variable {L : Type} [Field L] [NumberField L]

theorem ideal_iff_lem_42 (w : WittSubspaceNs940.primeSpectrumDef_62 L) (g : L ≃ₐ[ℚ] L) :
    WittSubspaceNs940.IsSchemesCurvesExistsPred16 w g ↔ g ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
  have supp_deg_mem_lem : ∀ x : 𝓞 L, algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := fun _ => rfl
  rw [Ideal.mem_inertia]
  constructor
  · intro h x
    rw [← w.valuation_lt_one_iff_mem (K := L)]
    change w.valuation L (algebraMap (𝓞 L) L (g • x - x)) < 1
    rw [map_sub, supp_deg_mem_lem]
    exact h _ (w.valuation_le_one x)
  · intro h y hy
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
    have hd : (d : 𝓞 L) ∉ w.asIdeal := d.2
    have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun hm =>
      hd (by simpa using w.asIdeal.sub_mem hm (h d))
    have hr : (g • n - n) * d - n * (g • (d : 𝓞 L) - d) ∈ w.asIdeal :=
      w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (h n)) (w.asIdeal.mul_mem_left _ (h d))
    have h_step_hyp_52672 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by
      rw [← map_mul, hnd]
    have heq : (g y - y) * (algebraMap (𝓞 L) L d * algebraMap (𝓞 L) L (g • (d : 𝓞 L))) =
        algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
      simp only [map_sub, map_mul, supp_deg_mem_lem]
      linear_combination (algebraMap (𝓞 L) L d) * h_step_hyp_52672 - g (algebraMap (𝓞 L) L d) * hnd
    have core_arithmetic_eq_lem_15176 := congrArg (w.valuation L) heq
    rw [map_mul, map_mul, (w.valuation_eq_one_iff_notMem).mpr hd,
      (w.valuation_eq_one_iff_notMem).mpr hgd, mul_one, mul_one] at core_arithmetic_eq_lem_15176
    rw [core_arithmetic_eq_lem_15176]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr hr

theorem padic_val_eq_lem_18 {F : Type} [Field F] [NumberField F] (P : WittSubspaceNs940.primeSpectrumDef_62 F) {q : ℕ}
    (hq : q.Prime)
    (h_ideal_hyp_104 : (q : 𝓞 F) ∈ P.asIdeal) : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) = (P.asIdeal.ramificationIdx ℤ :
        ℤ) := by
  have polynomial_rings_eq_lem_1442 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h_mem_hyp_2074 : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime polynomial_rings_eq_lem_1442).mpr (Nat.prime_iff_prime_int.mp hq)
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(q : ℤ)}, h_mem_hyp_2074, by simpa using polynomial_rings_eq_lem_1442⟩
  have h_eq_hyp_5534 : Ideal.span {(q : ℤ)} = P.asIdeal.under ℤ := by
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal := h_mem_hyp_2074.isMaximal (by simpa using polynomial_rings_eq_lem_1442)
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa [Ideal.mem_under] using h_ideal_hyp_104
  have : P.asIdeal.LiesOver v.asIdeal := ⟨h_eq_hyp_5534⟩
  have h := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
  rw [v.intValuation_singleton polynomial_rings_eq_lem_1442 rfl, Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot] at h
  have hcast : (q : F) = algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) q) := by simp
  rw [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, hcast, P.valuation_of_algebraMap, ← h, ← WithZero.exp_nsmul]
  simp

end ArtinGaloisNs2298

open ArtinGaloisNs2298 in
theorem artin_galois_eq_lem_5684 : WittSubspaceNs940.GaloisValStruct := by
  intro L F _ _ _ _ _ σ w P q γ hw hγ hP y
  let _ : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp [RingHom.algebraMap_toAlgebra])
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  set W := w.asIdeal
  have h_step_hyp_48220 : P.asIdeal = W.under (𝓞 F) := by
    ext x
    rw [Ideal.mem_under, ← P.valuation_lt_one_iff_mem (K := F), hP,
      ← w.valuation_lt_one_iff_mem (K := L)]
    rfl
  have h_ideal_hyp_104 : (q : 𝓞 F) ∈ P.asIdeal := by
    rw [h_step_hyp_48220, Ideal.mem_under, map_natCast]
    exact hw.2
  have h_step_hyp_30152 : (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)).toNat = (W.under (𝓞 F)).ramificationIdx ℤ := by
    rw [padic_val_eq_lem_18 P hw.1 h_ideal_hyp_104, h_step_hyp_48220, Int.toNat_natCast]
  have hI : Nat.card (W.inertia (L ≃ₐ[ℚ] L)) = W.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under ℤ) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[ℚ] L)]
  have matrix_eq_zero_lem_168 : Nat.card (W.inertia (L ≃ₐ[F] L)) = W.ramificationIdx (𝓞 F) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under (𝓞 F)) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[F] L)]
  have h_finrank_hyp_4 : W.ramificationIdx ℤ =
      (W.under (𝓞 F)).ramificationIdx ℤ * W.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (W.under (𝓞 F)) W
  let φ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
  have hφ : ∀ h x, φ h x = h x := fun _ _ => rfl
  have h_inj_hyp_330 : Function.Injective φ := fun a b hab => AlgEquiv.ext fun x => by
    rw [← hφ, hab, hφ]
  have hJI : (W.inertia (L ≃ₐ[F] L)).map φ ≤ W.inertia (L ≃ₐ[ℚ] L) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_inertia] at hh
    rw [Ideal.mem_inertia]
    exact hh
  have h_step_hyp_31224 : Nat.card ((W.inertia (L ≃ₐ[F] L)).map φ) = W.ramificationIdx (𝓞 F) := by
    rw [← matrix_eq_zero_lem_168]
    exact Subgroup.card_map_of_injective h_inj_hyp_330
  have hmem := artin_galois_mem_of_card_lem ((ideal_iff_lem_42 w γ).mp hγ.1)
    (fun h hh => hγ.2 h ((ideal_iff_lem_42 w h).mpr hh)) hJI
    (k := (W.under (𝓞 F)).ramificationIdx ℤ) (by rw [hI, h_step_hyp_31224, h_finrank_hyp_4]) Nat.card_pos.ne'
  obtain ⟨h, -, hh⟩ := Subgroup.mem_map.mp hmem
  rw [h_step_hyp_30152, ← hh, hφ]
  exact h.commutes y

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
