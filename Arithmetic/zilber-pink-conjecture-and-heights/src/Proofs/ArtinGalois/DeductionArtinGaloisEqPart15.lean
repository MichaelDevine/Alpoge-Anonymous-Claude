import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdeal70
import Proofs.WittSubspace.DeductionZmodEqPrime
import Proofs.ArtinGalois.DeductionIdealNotGalois
import Proofs.ArtinGalois.DeductionGaloisGaloisPrime
import Proofs.ArtinGalois.DeductionProdMemPrime
import Proofs.ArtinGalois.DeductionArtinGaloisIff
import Proofs.ArtinGalois.DeductionZmodIff36

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma artin_galois_eq_of_inj_lem_2 {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := witt_subspace_prop_of_inj_lem_2 ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma artin_galois_eq_lem_5142 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma artin_galois_prop_lem_1756 {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma artin_galois_eq_lem_1102 {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (artin_galois_exists_lem_838 : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (artin_galois_exists_lem_838.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma ideal_norm_ideal_le_of_fin_place_lem_14 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma artin_galois_prop_of_ideal_norm_ideal_lem {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := ideal_norm_ideal_le_of_fin_place_lem_14 hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma artin_galois_eq_lem_6880 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma artin_galois_prop_of_galois_lem_10 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (h_step_hyp_23158 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := artin_galois_eq_lem_6880 (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := artin_galois_eq_lem_6880 (K := K) hζ hQ b
    have hc : (a * b) • ζ = (b * a) • ζ := by
      rw [mul_smul, mul_smul, hf, he, smul_pow', smul_pow', he, hf, ← pow_mul, ← pow_mul, mul_comm e f]
    rw [mul_smul, hc, inv_smul_smul]
  have hr : AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hab (AlgEquiv.restrictNormalHom L a), inv_mul_cancel]
  have hL : ∀ x : L, ((b * a)⁻¹ * (a * b)) (algebraMap L M x) = algebraMap L M x := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes]
    change algebraMap L M ((AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b))) x) = _
    rw [hr, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (h_step_hyp_23158 _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open WittSubspaceNs4 in
private lemma artin_galois_eq_of_galois_ideal_lem_8 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (IdealCoprimeStruct K L m) = n)
    (hn : 0 < n) (x : IdealCoprimeStruct K L m) : x ^ n = 1 := by
  have : Finite (IdealCoprimeStruct K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := artin_galois_eq_lem_6314 K L m
  have hfin : ∀ y : IdealCoprimeStruct K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun k => y ^ k)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have h' : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h.symm
      exact mul_left_cancel h'
    · refine ⟨i - j, by omega, ?_⟩
      have h' : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h
      exact mul_left_cancel h'
  have hbij : Function.Bijective (fun u : (IdealCoprimeStruct K L m)ˣ => (u : IdealCoprimeStruct K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open WittSubspaceNs4 in
private lemma artin_galois_iff_of_galois_ideal_lem_2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : idealDef_70 K m) :
    IsIdealCoprimeIdealExistsPred K L m x.1 y.1 ↔ (x : IdealCoprimeStruct K L m) = y :=
  (Con.eq (artinGaloisDef_658 K L m)).symm

private lemma artin_galois_eq_lem_7554 {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem artin_galois_prop_of_galois_ideal_lem_6 (hH : DiffNormStruct) (h₁ : GaloisIdealFinrankStruct6) (h₂ : GaloisIdealFinrankStruct8)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (h_step_hyp_58514 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K L p → m ≤ p)
    (hidx : cardIdealDef_2 K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (matrix_linear_eq_lem_7668 : IsCoprime p m) (h_coprime_hyp : IsCoprime q₀ m)
    (hgen : orderOf (convexMeasureDef_12 K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : convexMeasureDef_12 K L p = convexMeasureDef_12 K L q₀ ^ a) : IsIdealCoprimeIdealExistsPred K L m p (q₀ ^ a) := by
  classical
  have h_eq_hyp_5272 : ∀ a b : Gal(L/K), a * b = b * a := artin_galois_eq_of_inj_lem_2 ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := ideal_norm_ideal_le_of_fin_place_lem_14 hq₀
  have h_lt_hyp_628 := ideal_norm_ideal_le_of_fin_place_lem_14 hp
  obtain ⟨Q₁, hQ₁, h_step_hyp_40520, h_step_hyp_18588, j₁, -, hj₁⟩ := zmod_eq_of_prime_lem_38 hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, h_step_hyp_18336, h_step_hyp_22090, j₂, -, hj₂⟩ := zmod_eq_of_prime_lem_38 h_lt_hyp_628 hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at h_step_hyp_40520 h_step_hyp_18336
  obtain ⟨⟨hd₁, h_step_hyp_11436⟩, hp₁, h_step_hyp_47540⟩ := h_step_hyp_40520
  obtain ⟨⟨⟨hd₂, h_step_hyp_54504⟩, hp₂, h_step_hyp_10798⟩, h12⟩ := h_step_hyp_18336
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have h_eq_hyp_3584 := artin_galois_prop_of_ideal_norm_ideal_lem hp hQ₁ hp₁
  have h_eq_hyp_6954 := artin_galois_prop_of_ideal_norm_ideal_lem hp hQ₂ hp₂
  have h_eq_hyp_5230 := artin_galois_prop_of_ideal_norm_ideal_lem hq₀ hQ₁ h_step_hyp_11436
  have h_eq_hyp_4566 := artin_galois_prop_of_ideal_norm_ideal_lem hq₀ hQ₂ h_step_hyp_54504
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, h_step_hyp_23158, h_step_hyp_30106⟩ :=
    GaloisGaloisPrimeStruct (K := K) (L := L) hQ₁ hQ₂
  have h_eq_hyp_4408 := artin_galois_prop_of_galois_lem_10 h_eq_hyp_5272 hζ₁ hζ₂ hQ₁.pos hQ₂.pos h_step_hyp_23158
  obtain ⟨g, h_ideal_mem_hyp_64, hg₁, hg₂⟩ := artin_galois_prop_of_galois_prime_lem_4 hζ₁ hζ₂ h_step_hyp_23158 hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (convexMeasureDef_12 K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => h_step_hyp_18588 (hQ₁.dvd_of_dvd_pow h)) h_step_hyp_22090
  have h_step_hyp_2524 : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have prop_fld_466 : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact h_step_hyp_2524 (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, h_step_hyp_16022, h_step_hyp_20142, u, hu, hfq⟩ := coprime_eq_of_galois_ideal_lem h_eq_hyp_4408 g prop_fld_466
  rw [Ideal.isCoprime_iff_sup_eq] at h_step_hyp_16022
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← h_step_hyp_16022]
    exact sup_le_sup_left Ideal.mul_le_left _
  have h_step_hyp_4534 : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← h_step_hyp_16022]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have h_step_hyp_36538 : (Q₁ : 𝓞 K) ∉ q := h_step_hyp_4534 (dvd_mul_right _ _)
  have h_step_hyp_53934 : (Q₂ : 𝓞 K) ∉ q := h_step_hyp_4534 (dvd_mul_left _ _)
  have h_ne_zero_hyp_30 : ¬ IsInfPlaceIdealIdealExistsPred K L q := by
    intro h
    apply hq.ne_top
    have h' := h_step_hyp_58514 q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, h_step_hyp_2918, h_step_hyp_29210⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have h_eq_hyp_1520 : P.under (𝓞 K) = q := h_step_hyp_29210.over.symm
  have h_le_hyp_9956 : IsArithFrobAt (𝓞 K) (convexMeasureDef_12 K M q) P := artin_galois_prop_of_galois_ideal_lem h_eq_hyp_4408 hq h_step_hyp_20142 P h_eq_hyp_1520
  have h_ne_zero_hyp_48 : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      convexMeasureDef_12 K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := ideal_norm_ideal_eq_of_galois_lem (convexMeasureDef_12 K M q) P h_le_hyp_9956 hζ.pow_eq_one hd
    rwa [h_eq_hyp_1520] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have h_step_hyp_63128 : convexMeasureDef_12 K L q = convexMeasureDef_12 K L q₀ ^ (a * u) := by
    have h1 := artin_galois_prop_of_galois_ideal_lem_12 (F := L) P (convexMeasureDef_12 K M q) h_le_hyp_9956
    have h_eq_hyp_5534 : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, h_eq_hyp_1520]
    have h2 := artin_galois_eq_of_galois_ideal_lem_4 h_eq_hyp_5272 (P.under (𝓞 L))
      (artin_galois_eq_of_galois_ideal_lem_10 h_ne_zero_hyp_30 _ h_eq_hyp_5534) _ h1
    rw [h_eq_hyp_5534] at h2
    rw [h2, hfq, hres, h_ideal_mem_hyp_64, ← pow_mul]
  have h_step_hyp_12294 : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← h_ne_zero_hyp_48 hζ₁ h_step_hyp_36538, hfq, artin_galois_eq_lem_5142 hg₁ u]
    rw [pow_mul]
    exact artin_galois_prop_lem_1756 hζ₁ hQ₁.pos e
  have h_ideal_norm_ideal_hyp_12 : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← h_ne_zero_hyp_48 hζ₂ h_step_hyp_53934, hfq, artin_galois_eq_lem_5142 hg₂ u]
    exact artin_galois_prop_lem_1756 hζ₂ hQ₂.pos e
  have h_step_hyp_57284 : IsIdealCoprimeIdealExistsPred K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, h_step_hyp_42484, hf₁, hu₁⟩ :=
      ideal_not_of_galois_prime_lem (K := K) (L := L) hQ₁
    refine artin_galois_prop_of_galois_prime_lem hH h₁ h₂ ψ hψ hQ₁ (by omega) h_step_hyp_42484 hf₁ hu₁ m hm h_step_hyp_58514 hq hq₀ hqm
      h_coprime_hyp h_step_hyp_36538 h_eq_hyp_5230 (a * u) h_step_hyp_63128 ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_step_hyp_12294
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have h_step_hyp_40506 : orderOf (convexMeasureDef_12 K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← h_ideal_mem_hyp_64, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (convexMeasureDef_12 K L q₀ ^ a) ^ (u * u') = convexMeasureDef_12 K L q₀ ^ a := by
    have e := pow_mod_orderOf (convexMeasureDef_12 K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (convexMeasureDef_12 K L q₀ ^ a) = 1 % orderOf (convexMeasureDef_12 K L q₀ ^ a) from
      hu'.of_dvd h_step_hyp_40506, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have h_lt_hyp_2044 : convexMeasureDef_12 K L p = convexMeasureDef_12 K L q ^ u' := by
    rw [ha, h_step_hyp_63128, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← artin_galois_eq_lem_5142 hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (artin_galois_prop_lem_1756 hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have h_step_hyp_14278 := orderOf_dvd_of_pow_eq_one hx
  have h_dvd_hyp_224 : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_ideal_norm_ideal_hyp_12
  have h_eq_hyp_5518 : IsIdealCoprimeIdealExistsPred K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, h_step_hyp_55156, hf₂, hu₂⟩ :=
      ideal_not_of_galois_prime_lem (K := K) (L := L) hQ₂
    refine artin_galois_prop_of_galois_prime_lem hH h₁ h₂ ψ hψ hQ₂ (by omega) h_step_hyp_55156 hf₂ hu₂ m hm h_step_hyp_58514 hp hq matrix_linear_eq_lem_7668 hqm
      h_eq_hyp_6954 h_step_hyp_53934 u' h_lt_hyp_2044 ?_ ?_
    · rw [h_dvd_hyp_224, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd h_step_hyp_14278, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [h_dvd_hyp_224, h_step_hyp_63128]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have matrix_linear_eq_lem_10524 : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left h_step_hyp_14278 hu.symm
      apply matrix_linear_eq_lem_10524.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (WittSubspaceNs4.IdealCoprimeStruct K L m) = Module.finrank K L :=
    (WittSubspaceNs4.card_eq_lem_450 K L m).trans hidx
  have h_step_hyp_768 : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ WittSubspaceNs4.idealDef_70 K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : WittSubspaceNs4.idealDef_70 K m := ⟨q₀, h_step_hyp_768 hq₀ h_coprime_hyp⟩
  let zmodDef_110 : WittSubspaceNs4.idealDef_70 K m := ⟨q, h_step_hyp_768 hq hqm⟩
  let MatrixLinearNs612 : WittSubspaceNs4.idealDef_70 K m := ⟨p, h_step_hyp_768 hp matrix_linear_eq_lem_7668⟩
  have e₁ : (zmodDef_110 : WittSubspaceNs4.IdealCoprimeStruct K L m) = (X₀ : WittSubspaceNs4.IdealCoprimeStruct K L m) ^ (a * u) := by
    rw [← artin_galois_eq_lem_7554]
    exact (artin_galois_iff_of_galois_ideal_lem_2 zmodDef_110 (X₀ ^ (a * u))).1 h_step_hyp_57284
  have e₂ : (MatrixLinearNs612 : WittSubspaceNs4.IdealCoprimeStruct K L m) = (zmodDef_110 : WittSubspaceNs4.IdealCoprimeStruct K L m) ^ u' := by
    rw [← artin_galois_eq_lem_7554]
    exact (artin_galois_iff_of_galois_ideal_lem_2 MatrixLinearNs612 (zmodDef_110 ^ u')).1 h_eq_hyp_5518
  have h_step_hyp_43738 : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : WittSubspaceNs4.IdealCoprimeStruct K L m) ^ (a * (u * u')) = (X₀ : WittSubspaceNs4.IdealCoprimeStruct K L m) ^ a :=
    artin_galois_eq_lem_1102 hn (artin_galois_eq_of_galois_ideal_lem_8 m hcard hn _) h_step_hyp_43738
  have e₄ : (MatrixLinearNs612 : WittSubspaceNs4.IdealCoprimeStruct K L m) =
      ((X₀ ^ a : WittSubspaceNs4.idealDef_70 K m) : WittSubspaceNs4.IdealCoprimeStruct K L m) := by
    rw [artin_galois_eq_lem_7554, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (artin_galois_iff_of_galois_ideal_lem_2 MatrixLinearNs612 (X₀ ^ a)).2 e₄

end

end ArtinGaloisNs1706

end Deduction
