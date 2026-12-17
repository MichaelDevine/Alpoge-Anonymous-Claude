import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.NumberField.NumberFieldPlaceIdeal9
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

section Aux

open scoped Classical

open UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

private lemma le_of_ideal_lem_49 (I q : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hq : q ∈ normalizedFactors I) : q.IsMaximal ∧ I ≤ q := by
  have aux_sym_2439 : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
  rw [Ideal.mem_normalizedFactors_iff hI] at hq
  exact ⟨hq.1.isMaximal aux_sym_2439, hq.2⟩

private lemma multiset_eq_zero_of_ideal_lem (I q : Ideal (𝓞 K)) (h : ¬ I ≤ q) :
    Multiset.count q (normalizedFactors I) = 0 := by
  by_cases hI : I = ⊥
  · exact absurd (hI ▸ bot_le) h
  exact Multiset.count_eq_zero.mpr fun hq => h (le_of_ideal_lem_49 I q hI hq).2

private lemma eq_of_ideal_multiset_lem (X Y : Ideal (𝓞 K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (h : ∀ q : Ideal (𝓞 K), q.IsMaximal →
      Multiset.count q (normalizedFactors X) = Multiset.count q (normalizedFactors Y)) :
    X = Y := by
  have aux_sym_6672 : normalizedFactors X = normalizedFactors Y := by
    ext q
    by_cases hq : q.IsMaximal
    · exact h q hq
    · rw [Multiset.count_eq_zero.mpr (fun hm => hq (le_of_ideal_lem_49 X q hX hm).1),
        Multiset.count_eq_zero.mpr (fun hm => hq (le_of_ideal_lem_49 Y q hY hm).1)]
  rw [← Ideal.prod_normalizedFactors_eq_self hX, ← Ideal.prod_normalizedFactors_eq_self hY, aux_sym_6672]

private lemma aux_lem_13075 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ A B : Ideal (𝓞 K), I = A * B ∧ AuxNs5840 K S A ∧ idealFinsetDef_6 K S B := by
  have key : ∀ N : Multiset (Ideal (𝓞 K)), N ≤ normalizedFactors I → ∀ Q : Ideal (𝓞 K),
      Q.IsMaximal → N.prod ≤ Q → ∃ a ∈ N, a = Q := by
    intro N hN Q hQ hle
    have hIN : I ≤ N.prod := by
      apply Ideal.le_of_dvd
      calc N.prod ∣ (normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hN
        _ = I := Ideal.prod_normalizedFactors_eq_self hI
    have h_step_17208 : Q ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIN.trans hle))
    have hpr : Prime Q := Ideal.prime_of_isPrime h_step_17208 hQ.isPrime
    obtain ⟨a, ha, hQa⟩ := hpr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
    refine ⟨a, ha, ?_⟩
    exact (le_of_ideal_lem_49 I a hI (Multiset.mem_of_le hN ha)).1.eq_of_le hQ.ne_top
      (Ideal.le_of_dvd hQa)
  refine ⟨((normalizedFactors I).filter (· ∈ S)).prod,
    ((normalizedFactors I).filter (fun a => ¬ a ∈ S)).prod, ?_, ?_, ?_⟩
  · rw [Multiset.prod_filter_mul_prod_filter_not, Ideal.prod_normalizedFactors_eq_self hI]
  · intro Q hQ hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) Q hQ hle
    exact (Multiset.mem_filter.mp ha).2
  · intro p hp hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) p (hS p hp) hle
    exact (Multiset.mem_filter.mp ha).2 hp

omit [NumberField K] in
private lemma ne_of_ideal_lem_7 (A B : Ideal (𝓞 K)) (h : A * B ≠ ⊥) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor <;> rintro rfl <;> simp at h

private lemma multiset_mem_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (I A B : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (h_step_30341 : I = A * B) (hA : AuxNs5840 K S A) (hB : idealFinsetDef_6 K S B) (q : Ideal (𝓞 K))
    (hq : q.IsMaximal) :
    Multiset.count q (normalizedFactors B) =
      if q ∈ S then 0 else Multiset.count q (normalizedFactors I) := by
  obtain ⟨h_step_37854, hB0⟩ := ne_of_ideal_lem_7 A B (h_step_30341 ▸ hI)
  split_ifs with h_step_32101
  · exact multiset_eq_zero_of_ideal_lem B q (hB q h_step_32101)
  · rw [h_step_30341, normalizedFactors_mul h_step_37854 hB0, Multiset.count_add,
      multiset_eq_zero_of_ideal_lem A q (fun h => h_step_32101 (hA q hq h)), zero_add]

private lemma mem_of_ideal_finset_lem_2 (S : Finset (Ideal (𝓞 K))) (k : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K m p ≤ k) (z : 𝓞 K) (hz : ∀ p ∈ S, z ∈ p ^ k) :
    z ∈ m := by
  by_cases h_step_18726 : z = 0
  · rw [h_step_18726]; exact m.zero_mem
  have hs0 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hm hs0, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors m
  · obtain ⟨hqm, aux_sym_1714⟩ := le_of_ideal_lem_49 m q hm hq
    have h_step_32101 := hsupp q hqm aux_sym_1714
    have hirr : Irreducible q := (prime_of_normalized_factor q hq).irreducible
    have aux_sym_2439 : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
    have hdvd : q ^ k ∣ Ideal.span {z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hz q h_step_32101))
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k aux_sym_2439) hs0).mp hdvd
    have hc := Multiset.count_le_of_le q hle
    rw [normalizedFactors_of_irreducible_pow hirr, normalize_eq, Multiset.count_replicate_self] at hc
    exact (hk q h_step_32101).trans hc
  · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _

end Aux


variable {K : Type} [Field K] [NumberField K]

theorem aux_lem_24918 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (aux_sym_446 : AuxNs3766.AuxNs5869.numberFieldIdealDef_4 K (· ∈ S)) (d : aux_sym_851 K) (h_step_38824 : d.aux_sym_4017 = ∅)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, AuxNs3766.AuxNs5869.aux_sym_199 K d.modulus p ≤ k)
    (hd : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I d.modulus → d.toFun I ^ n = 1) :
    ∃ θ : Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k →* ℂˣ, ∀ ρ : Ideal (𝓞 K) → Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k,
      idealFinsetDef_2 K n S k ρ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → idealFinsetDef_6 K S I → (θ (ρ I) : ℂ) = d.toFun I := by
  classical
  obtain ⟨δ, hδ⟩ := ideal_complex_eq_of_finset_lem d S hS hsupp
  have hcop : ∀ B : Ideal (𝓞 K), idealFinsetDef_6 K S B → IsCoprime B d.modulus := by
    intro B hB
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hB Q (hsupp Q hQ (le_sup_right.trans hle)) (le_sup_left.trans hle)
  have aux_sym_8036 : ∀ x : 𝓞 K, x ≠ 0 → (x : K) ≠ 0 := fun x hx => RingOfIntegers.coe_ne_zero_iff.mpr hx
  have h_step_26873 : ∀ x : 𝓞 K, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have aux_sym_2202 : ∀ x : 𝓞 K, (∀ p ∈ S, x ∉ p) → idealFinsetDef_6 K S (Ideal.span {x}) :=
    fun x hx p hp h => hx p hp ((Ideal.span_singleton_le_iff_mem _).mp h)
  have h_step_43002 : ∀ v : Kˣ, ∃ r s : 𝓞 K, ∃ (hr : r ≠ 0) (hs : s ≠ 0),
      v = Units.mk0 (r : K) (aux_sym_8036 r hr) * (Units.mk0 (s : K) (aux_sym_8036 s hs))⁻¹ ∧
        (v : K) * (s : K) = (r : K) := by
    intro v
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (v : K)
    have hs : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hr : r ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact v.ne_zero h
      · exact hs (RingOfIntegers.coe_eq_zero_iff.mp h)
    refine ⟨r, s, hr, hs, ?_, h⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [eq_mul_inv_iff_mul_eq₀ (aux_sym_8036 _ hs)]
    exact h
  have aux_sym_1515 : ∀ (x : 𝓞 K) (hx : x ≠ 0), ∃ B : Ideal (𝓞 K), idealFinsetDef_6 K S B ∧ B ≠ ⊥ ∧
      (∃ A, Ideal.span {x} = A * B ∧ AuxNs5840 K S A) ∧
        (δ (Units.mk0 (x : K) (aux_sym_8036 x hx)) : ℂ) = d.toFun B := by
    intro x hx
    obtain ⟨A, B, hAB, hA, hB⟩ := aux_lem_13075 S hS _ (h_step_26873 x hx)
    exact ⟨B, hB, (ne_of_ideal_lem_7 A B (hAB ▸ h_step_26873 x hx)).2, ⟨A, hAB, hA⟩,
      hδ x _ A B rfl hAB hA hB⟩
  have aux_sym_5181 : idealSubgroupFinsetDef_2 K n S k ≤ δ.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro u ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      have aux_sym_5406 : ∀ (x : 𝓞 K) (hx : x ≠ 0), δ (Units.mk0 (x : K) (aux_sym_8036 x hx)) ^ n = 1 := by
        intro x hx
        obtain ⟨B, hB, hB0, -, aux_sym_6589⟩ := aux_sym_1515 x hx
        ext
        rw [Units.val_pow_eq_pow_val, aux_sym_6589, Units.val_one]
        exact hd B hB0 (hcop B hB)
      obtain ⟨r, s, hr, hs, aux_sym_6589, -⟩ := h_step_43002 v
      rw [powMonoidHom_apply, map_pow, aux_sym_6589, map_mul, map_inv, mul_pow, inv_pow, aux_sym_5406 r hr,
        aux_sym_5406 s hs, inv_one, mul_one]
    · intro γ hγ
      rw [MonoidHom.mem_ker]
      have h_step_41685 : ∀ p ∈ S, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (γ : K) * (y : K) = (x : K) ∧
          x - y ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        unfold idealSubgroupFinsetDef_4 at hγ
        rw [Subgroup.mem_iInf] at hγ
        exact (AuxNs3766.AuxNs5869.iff_of_ideal_lem_15 p k γ).mp (Subgroup.mem_iInf.mp (hγ p) hp)
      choose! aux_sym_2789 aux_sym_886 hxf hyf h_step_24131 h_step_28689 using h_step_41685
      obtain ⟨s, hs0, hsS, w, hw⟩ : ∃ s : 𝓞 K, s ≠ 0 ∧ (∀ p ∈ S, s ∉ p) ∧
          ∃ w : 𝓞 K, (s : K) * (γ : K) = (w : K) := by
        by_cases h_step_35753 : S = ∅
        · obtain ⟨r, s, hr, hs, -, hrs⟩ := h_step_43002 γ
          exact ⟨s, hs, by simp [h_step_35753], r, by rw [mul_comm]; exact hrs⟩
        · let D : Ideal (𝓞 K) := Ideal.span {t | ∃ p ∈ S, t = aux_sym_886 p}
          have hD : ∀ t ∈ D, ∃ w : 𝓞 K, (t : K) * (γ : K) = (w : K) := by
            intro t ht
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨p, hp, rfl⟩ := ht
              exact ⟨aux_sym_2789 p, by rw [mul_comm]; exact h_step_24131 p hp⟩
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨aux_sym_4203, hwa⟩ := ha
              obtain ⟨aux_sym_9191, hwb⟩ := hb
              refine ⟨aux_sym_4203 + aux_sym_9191, ?_⟩
              rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add,
                map_add, add_mul]
              exact congrArg₂ (· + ·) hwa hwb
            | smul c a _ ha =>
              obtain ⟨aux_sym_4203, hwa⟩ := ha
              refine ⟨c * aux_sym_4203, ?_⟩
              rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
                map_mul, map_mul, mul_assoc]
              exact congrArg _ hwa
          have h_step_13365 : ∀ p ∈ S, IsCoprime D p := by
            intro p hp
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h
            have heq := (hS p hp).eq_of_le h le_sup_right
            have hmem : aux_sym_886 p ∈ D ⊔ p := Ideal.mem_sup_left (Ideal.subset_span ⟨p, hp, rfl⟩)
            rw [← heq] at hmem
            exact hyf p hp hmem
          have hcp : IsCoprime D (∏ p ∈ S, p) := IsCoprime.prod_right h_step_13365
          rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcp
          obtain ⟨s, h_step_33768, t, ht, hst⟩ := hcp
          have hsS : ∀ p ∈ S, s ∉ p := by
            intro p hp aux_sym_2720
            have htp : t ∈ p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp) ht
            exact (hS p hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hst ▸ p.add_mem aux_sym_2720 htp))
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr h_step_35753
          exact ⟨s, fun h => hsS p0 hp0 (h ▸ p0.zero_mem), hsS, hD s h_step_33768⟩
      have hr0 : w ≠ 0 := by
        rintro rfl
        have h0 : ((0 : 𝓞 K) : K) = 0 := map_zero _
        rw [h0, mul_eq_zero] at hw
        exact hw.elim (aux_sym_8036 s hs0) γ.ne_zero
      have hwy : ∀ p ∈ S, w * aux_sym_886 p = s * aux_sym_2789 p := by
        intro p hp
        have h1 := h_step_24131 p hp
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_mul]
        linear_combination (-((aux_sym_886 p : 𝓞 K) : K)) * hw + (s : K) * h1
      have hrS : ∀ p ∈ S, w ∉ p := by
        intro p hp hwp
        have := (hS p hp).isPrime
        have h2 : s * aux_sym_2789 p ∈ p := hwy p hp ▸ p.mul_mem_right _ hwp
        rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h | h
        exacts [hsS p hp h, hxf p hp h]
      have h_step_38508 : ∀ p ∈ S, w - s ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        have h1 : (w - s) * aux_sym_886 p ∈ p ^ k := by
          have e : (w - s) * aux_sym_886 p = s * (aux_sym_2789 p - aux_sym_886 p) := by
            rw [sub_mul, hwy p hp]; ring
          rw [e]; exact Ideal.mul_mem_left _ _ (h_step_28689 p hp)
        rcases Ideal.IsPrime.mem_pow_mul p h1 with h | h
        exacts [h, absurd h (hyf p hp)]
      have h_step_31256 : w - s ∈ d.modulus :=
        mem_of_ideal_finset_lem_2 S k d.modulus d.aux_sym_10837 hsupp hk _ h_step_38508
      obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 K, a ≠ 0 ∧ s * a - 1 ∈ d.modulus := by
        have hc := hcop _ (aux_sym_2202 s hsS)
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hc
        obtain ⟨aux_sym_2778, hy1, y2, hy2, hy⟩ := hc
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
        have hsa : s * a - 1 ∈ d.modulus := by
          have e : s * a - 1 = -y2 := by linear_combination hy
          rw [e]; exact d.modulus.neg_mem hy2
        by_cases ha0 : a = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (1 : 𝓞 K) ∈ d.modulus := by simpa [ha0] using d.modulus.neg_mem hsa
          rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
        · exact ⟨a, ha0, hsa⟩
      have aux_sym_8200 : ∀ x : 𝓞 K, x ≠ 0 → x * a - 1 ∈ d.modulus →
          d.toFun (Ideal.span {x}) * d.toFun (Ideal.span {a}) = 1 := by
        intro x hx hxa
        rw [← d.map_mul, Ideal.span_singleton_mul_span_singleton,
          d.map_span _ (mul_ne_zero hx ha0) hxa, h_step_38824, Finset.prod_empty]
      have hwa : w * a - 1 ∈ d.modulus := by
        have e : w * a - 1 = (w - s) * a + (s * a - 1) := by ring
        rw [e]; exact d.modulus.add_mem (d.modulus.mul_mem_right _ h_step_31256) ha
      have h1 := aux_sym_8200 w hr0 hwa
      have h2 := aux_sym_8200 s hs0 ha
      have hda : d.toFun (Ideal.span {a}) ≠ 0 := fun h => by
        rw [h, mul_zero] at h2; exact zero_ne_one h2
      have heq : d.toFun (Ideal.span {w}) = d.toFun (Ideal.span {s}) :=
        mul_right_cancel₀ hda (h1.trans h2.symm)
      have h_step_12524 : ∀ (x : 𝓞 K) (hx : x ≠ 0), (∀ p ∈ S, x ∉ p) →
          (δ (Units.mk0 (x : K) (aux_sym_8036 x hx)) : ℂ) = d.toFun (Ideal.span {x}) := by
        intro x hx hxS
        refine hδ x _ ⊤ _ rfl (by rw [Ideal.top_mul]) ?_ (aux_sym_2202 x hxS)
        intro Q hQ hle
        exact (hQ.ne_top (top_le_iff.mp hle)).elim
      have hγ' : γ = Units.mk0 (w : K) (aux_sym_8036 w hr0) * (Units.mk0 (s : K) (aux_sym_8036 s hs0))⁻¹ := by
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [eq_mul_inv_iff_mul_eq₀ (aux_sym_8036 s hs0), mul_comm]
        exact hw
      rw [hγ', map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_step_12524 w hr0 hrS, h_step_12524 s hs0 hsS, heq]
    · intro u hu
      rw [MonoidHom.mem_ker]
      obtain ⟨r, s, hr, hs, aux_sym_6589, hrs⟩ := h_step_43002 u
      obtain ⟨aux_sym_10325, h_step_46061, h_step_2950, ⟨aux_sym_6599, h_step_37677, h_step_25218⟩, h_step_714⟩ := aux_sym_1515 r hr
      obtain ⟨AuxStruct50, hBs, h_step_27672, ⟨As, h_step_33414, hAs⟩, hvs⟩ := aux_sym_1515 s hs
      have hB : aux_sym_10325 = AuxStruct50 := by
        apply eq_of_ideal_multiset_lem aux_sym_10325 AuxStruct50 h_step_2950 h_step_27672
        intro q hq
        rw [multiset_mem_of_ideal_finset_lem S _ aux_sym_6599 aux_sym_10325 (h_step_26873 r hr) h_step_37677 h_step_25218 h_step_46061 q hq,
          multiset_mem_of_ideal_finset_lem S _ As AuxStruct50 (h_step_26873 s hs) h_step_33414 hAs hBs q hq]
        split_ifs with h_step_32101
        · rfl
        · have h_step_22354 : u ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K q 0 := by
            unfold AuxNs3766.AuxNs5869.idealSubgroupFinsetDef at hu
            rw [Subgroup.mem_iInf] at hu
            exact Subgroup.mem_iInf.mp (hu q) ⟨hq, h_step_32101⟩
          have := hq.isPrime
          obtain ⟨x, y, hx, hy, hxy, -⟩ := (AuxNs3766.AuxNs5869.iff_of_ideal_lem_15 q 0 u).mp h_step_22354
          have hx0 : x ≠ 0 := fun h => hx (h ▸ q.zero_mem)
          have hy0 : y ≠ 0 := fun h => hy (h ▸ q.zero_mem)
          have hint : r * y = s * x := by
            apply RingOfIntegers.coe_injective
            rw [map_mul, map_mul]
            linear_combination (-(y : K)) * hrs + (s : K) * hxy
          have h := congrArg
            (fun z => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})))
            hint
          simp only [← Ideal.span_singleton_mul_span_singleton] at h
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (h_step_26873 r hr) (h_step_26873 y hy0),
            UniqueFactorizationMonoid.normalizedFactors_mul (h_step_26873 s hs) (h_step_26873 x hx0),
            Multiset.count_add, Multiset.count_add,
            multiset_eq_zero_of_ideal_lem (Ideal.span {y}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            multiset_eq_zero_of_ideal_lem (Ideal.span {x}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            add_zero, add_zero] at h
          exact h
      rw [aux_sym_6589, map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_step_714, hvs, hB]
  refine ⟨QuotientGroup.lift _ δ aux_sym_5181, ?_⟩
  intro ρ hρ I hI hIS
  obtain ⟨J, a, b, ha, hb, aux_sym_5952, hab, h_step_18954⟩ := aux_sym_446 I hI
  have hu : ((Units.mk0 (b : K) (aux_sym_8036 b hb) * (Units.mk0 (a : K) (aux_sym_8036 a ha))⁻¹ : Kˣ) : K) *
      (a : K) = b := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel_right₀ (aux_sym_8036 a ha) _
  rw [hρ I J a b _ hI aux_sym_5952 ha h_step_18954 hab hu, QuotientGroup.lift_mk, map_mul, map_inv]
  obtain ⟨aux_sym_7615, h_step_37978, h_step_8202, ⟨aux_sym_3372, h_step_49629, hAa⟩, hva⟩ := aux_sym_1515 a ha
  obtain ⟨aux_sym_9057, h_step_16121, h_step_20652, ⟨Ab, h_step_37592, h_step_51502⟩, hvb⟩ := aux_sym_1515 b hb
  have hBI : aux_sym_7615 * I = aux_sym_9057 := by
    apply eq_of_ideal_multiset_lem _ _ (fun h => (Ideal.mul_eq_bot.mp h).elim h_step_8202 hI) h_step_20652
    intro q hq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul h_step_8202 hI, Multiset.count_add,
      multiset_mem_of_ideal_finset_lem S _ aux_sym_3372 aux_sym_7615 (h_step_26873 a ha) h_step_49629 hAa h_step_37978 q hq,
      multiset_mem_of_ideal_finset_lem S _ Ab aux_sym_9057 (h_step_26873 b hb) h_step_37592 h_step_51502 h_step_16121 q hq]
    split_ifs with h_step_32101
    · rw [multiset_eq_zero_of_ideal_lem I q (hIS q h_step_32101)]
    · have h := congrArg (fun X => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors X)) hab
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (h_step_26873 a ha) hI,
        UniqueFactorizationMonoid.normalizedFactors_mul (h_step_26873 b hb) aux_sym_5952, Multiset.count_add,
        Multiset.count_add, multiset_eq_zero_of_ideal_lem J q (fun h => h_step_32101 (h_step_18954 q hq h)), add_zero] at h
      exact h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hvb, hva, ← hBI, d.map_mul]
  have hda : d.toFun aux_sym_7615 ≠ 0 := fun h => ((d.eq_zero_iff aux_sym_7615 h_step_8202).mp h) (hcop aux_sym_7615 h_step_37978)
  rw [mul_comm (d.toFun aux_sym_7615), mul_assoc, mul_inv_cancel₀ hda, mul_one]

end

end AuxNs288.AuxNs3937.AuxNs1215
