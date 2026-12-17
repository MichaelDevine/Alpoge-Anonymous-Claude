import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace17
import Proofs.NumberField.NumberFieldPlacePolyLt5
import Proofs.Galois.GaloisNumberFieldPlaceEq9
import Proofs.Galois.GaloisNumberFieldPlaceEq15
import Proofs.Galois.GaloisNumberFieldPlaceEq13
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff4
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff8

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma eq_of_complex_lem_54 {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := of_complex_lem_147 ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma eq_of_number_field_lem_32 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma aux_lem_18503 {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma aux_eq_lem_1870 {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (aux_sym_8910 : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (aux_sym_8910.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma aux_sym_4864 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma of_number_field_ideal_lem_8 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := aux_sym_4864 hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma eq_of_number_field_lem_41 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma eq_of_galois_number_field_lem_4 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (h_step_20500 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := eq_of_number_field_lem_41 (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := eq_of_number_field_lem_41 (K := K) hζ hQ b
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
  exact (inv_mul_eq_one.1 (h_step_20500 _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open aux_sym_28 in
private lemma eq_of_galois_number_field_lem_7 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (aux_sym_5508 K L m) = n)
    (hn : 0 < n) (x : aux_sym_5508 K L m) : x ^ n = 1 := by
  have : Finite (aux_sym_5508 K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := aux_lem_20153 K L m
  have hfin : ∀ y : aux_sym_5508 K L m, IsOfFinOrder y := by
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
  have hbij : Function.Bijective (fun u : (aux_sym_5508 K L m)ˣ => (u : aux_sym_5508 K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open aux_sym_28 in
private lemma iff_of_galois_number_field_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : idealSubmonoidDef K m) :
    idealAlgHomDef K L m x.1 y.1 ↔ (x : aux_sym_5508 K L m) = y :=
  (Con.eq (auxDef_5677 K L m)).symm

private lemma aux_eq_lem_12007 {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem of_galois_number_field_lem_13 (hH : numberFieldComplexDerivDef_4) (h₁ : galoisNumberFieldFinrankDef_13) (h₂ : galoisNumberFieldFinrankDef_19)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (h_step_51797 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K L p → m ≤ p)
    (hidx : idealCardDef_2 K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (aux_sym_6094 : IsCoprime p m) (h_step_956 : IsCoprime q₀ m)
    (hgen : orderOf (aux_decl_111 K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : aux_decl_111 K L p = aux_decl_111 K L q₀ ^ a) : idealAlgHomDef K L m p (q₀ ^ a) := by
  classical
  have h_step_30451 : ∀ a b : Gal(L/K), a * b = b * a := eq_of_complex_lem_54 ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := aux_sym_4864 hq₀
  have h_step_16365 := aux_sym_4864 hp
  obtain ⟨Q₁, hQ₁, h_step_35779, h_step_16429, j₁, -, hj₁⟩ := zmod_prime_lt_lem hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, h_step_16210, h_step_19539, j₂, -, hj₂⟩ := zmod_prime_lt_lem h_step_16365 hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at h_step_35779 h_step_16210
  obtain ⟨⟨hd₁, h_step_10037⟩, hp₁, h_step_42030⟩ := h_step_35779
  obtain ⟨⟨⟨hd₂, h_step_48263⟩, hp₂, h_step_9474⟩, h12⟩ := h_step_16210
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have h_step_20363 := of_number_field_ideal_lem_8 hp hQ₁ hp₁
  have h_step_39861 := of_number_field_ideal_lem_8 hp hQ₂ hp₂
  have h_step_30294 := of_number_field_ideal_lem_8 hq₀ hQ₁ h_step_10037
  have h_step_26466 := of_number_field_ideal_lem_8 hq₀ hQ₂ h_step_48263
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, h_step_20500, h_step_26584⟩ :=
    galois_number_field_eq_of_prime_lem_2 (K := K) (L := L) hQ₁ hQ₂
  have h_step_25157 := eq_of_galois_number_field_lem_4 h_step_30451 hζ₁ hζ₂ hQ₁.pos hQ₂.pos h_step_20500
  obtain ⟨g, h_step_54951, hg₁, hg₂⟩ := eq_of_galois_number_field_lem_6 hζ₁ hζ₂ h_step_20500 hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (aux_decl_111 K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => h_step_16429 (hQ₁.dvd_of_dvd_pow h)) h_step_19539
  have h_step_2166 : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have aux_sym_2510 : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact h_step_2166 (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, h_step_14143, h_step_17819, u, hu, hfq⟩ := ideal_coprime_eq_of_galois_lem h_step_25157 g aux_sym_2510
  rw [Ideal.isCoprime_iff_sup_eq] at h_step_14143
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← h_step_14143]
    exact sup_le_sup_left Ideal.mul_le_left _
  have h_step_3981 : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← h_step_14143]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have h_step_32244 : (Q₁ : 𝓞 K) ∉ q := h_step_3981 (dvd_mul_right _ _)
  have h_step_47736 : (Q₂ : 𝓞 K) ∉ q := h_step_3981 (dvd_mul_left _ _)
  have h_step_960 : ¬ idealDef_114 K L q := by
    intro h
    apply hq.ne_top
    have h' := h_step_51797 q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, h_step_2512, h_step_25805⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have h_step_8840 : P.under (𝓞 K) = q := h_step_25805.over.symm
  have h_step_35481 : IsArithFrobAt (𝓞 K) (aux_decl_111 K M q) P := of_galois_number_field_lem h_step_25157 hq h_step_17819 P h_step_8840
  have h_step_1297 : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      aux_decl_111 K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := ideal_eq_of_galois_number_field_lem (aux_decl_111 K M q) P h_step_35481 hζ.pow_eq_one hd
    rwa [h_step_8840] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have h_step_55905 : aux_decl_111 K L q = aux_decl_111 K L q₀ ^ (a * u) := by
    have h1 := of_galois_number_field_lem_24 (F := L) P (aux_decl_111 K M q) h_step_35481
    have h_step_31812 : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, h_step_8840]
    have h2 := eq_of_galois_number_field_lem h_step_30451 (P.under (𝓞 L))
      (eq_of_galois_number_field_lem_9 h_step_960 _ h_step_31812) _ h1
    rw [h_step_31812] at h2
    rw [h2, hfq, hres, h_step_54951, ← pow_mul]
  have h_step_10834 : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← h_step_1297 hζ₁ h_step_32244, hfq, eq_of_number_field_lem_32 hg₁ u]
    rw [pow_mul]
    exact aux_lem_18503 hζ₁ hQ₁.pos e
  have h_step_40418 : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← h_step_1297 hζ₂ h_step_47736, hfq, eq_of_number_field_lem_32 hg₂ u]
    exact aux_lem_18503 hζ₂ hQ₂.pos e
  have h_step_50696 : idealAlgHomDef K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, h_step_37497, hf₁, hu₁⟩ :=
      galois_number_field_eq_of_prime_lem (K := K) (L := L) hQ₁
    refine of_galois_number_field_lem_7 hH h₁ h₂ ψ hψ hQ₁ (by omega) h_step_37497 hf₁ hu₁ m hm h_step_51797 hq hq₀ hqm
      h_step_956 h_step_32244 h_step_30294 (a * u) h_step_55905 ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_step_10834
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have h_step_35766 : orderOf (aux_decl_111 K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← h_step_54951, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (aux_decl_111 K L q₀ ^ a) ^ (u * u') = aux_decl_111 K L q₀ ^ a := by
    have e := pow_mod_orderOf (aux_decl_111 K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (aux_decl_111 K L q₀ ^ a) = 1 % orderOf (aux_decl_111 K L q₀ ^ a) from
      hu'.of_dvd h_step_35766, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have h_step_49230 : aux_decl_111 K L p = aux_decl_111 K L q ^ u' := by
    rw [ha, h_step_55905, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← eq_of_number_field_lem_32 hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (aux_lem_18503 hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have h_step_12583 := orderOf_dvd_of_pow_eq_one hx
  have h_step_48168 : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_step_40418
  have h_step_31704 : idealAlgHomDef K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, h_step_48828, hf₂, hu₂⟩ :=
      galois_number_field_eq_of_prime_lem (K := K) (L := L) hQ₂
    refine of_galois_number_field_lem_7 hH h₁ h₂ ψ hψ hQ₂ (by omega) h_step_48828 hf₂ hu₂ m hm h_step_51797 hp hq aux_sym_6094 hqm
      h_step_39861 h_step_47736 u' h_step_49230 ?_ ?_
    · rw [h_step_48168, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd h_step_12583, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [h_step_48168, h_step_55905]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have aux_sym_8282 : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left h_step_12583 hu.symm
      apply aux_sym_8282.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (aux_sym_28.aux_sym_5508 K L m) = Module.finrank K L :=
    (aux_sym_28.card_eq_lem_129 K L m).trans hidx
  have h_step_637 : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ aux_sym_28.idealSubmonoidDef K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : aux_sym_28.idealSubmonoidDef K m := ⟨q₀, h_step_637 hq₀ h_step_956⟩
  let aux_sym_3168 : aux_sym_28.idealSubmonoidDef K m := ⟨q, h_step_637 hq hqm⟩
  let aux_sym_2118 : aux_sym_28.idealSubmonoidDef K m := ⟨p, h_step_637 hp aux_sym_6094⟩
  have e₁ : (aux_sym_3168 : aux_sym_28.aux_sym_5508 K L m) = (X₀ : aux_sym_28.aux_sym_5508 K L m) ^ (a * u) := by
    rw [← aux_eq_lem_12007]
    exact (iff_of_galois_number_field_lem aux_sym_3168 (X₀ ^ (a * u))).1 h_step_50696
  have e₂ : (aux_sym_2118 : aux_sym_28.aux_sym_5508 K L m) = (aux_sym_3168 : aux_sym_28.aux_sym_5508 K L m) ^ u' := by
    rw [← aux_eq_lem_12007]
    exact (iff_of_galois_number_field_lem aux_sym_2118 (aux_sym_3168 ^ u')).1 h_step_31704
  have h_step_38640 : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : aux_sym_28.aux_sym_5508 K L m) ^ (a * (u * u')) = (X₀ : aux_sym_28.aux_sym_5508 K L m) ^ a :=
    aux_eq_lem_1870 hn (eq_of_galois_number_field_lem_7 m hcard hn _) h_step_38640
  have e₄ : (aux_sym_2118 : aux_sym_28.aux_sym_5508 K L m) =
      ((X₀ ^ a : aux_sym_28.idealSubmonoidDef K m) : aux_sym_28.aux_sym_5508 K L m) := by
    rw [aux_eq_lem_12007, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (iff_of_galois_number_field_lem aux_sym_2118 (X₀ ^ a)).2 e₄

end

end AuxNs3766

end AuxNs288
