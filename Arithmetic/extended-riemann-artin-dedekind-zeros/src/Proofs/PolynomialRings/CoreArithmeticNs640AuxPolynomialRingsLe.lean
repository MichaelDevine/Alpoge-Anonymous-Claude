import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.WittSubspace.CoreArithmeticNs640PrimeProd10
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

section Aux

open scoped Classical

open UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

private lemma polynomial_rings_le_of_ideal_lem_2 (I q : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hq : q ∈ normalizedFactors I) : q.IsMaximal ∧ I ≤ q := by
  have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
  rw [Ideal.mem_normalizedFactors_iff hI] at hq
  exact ⟨hq.1.isMaximal polynomial_rings_eq_lem_1442, hq.2⟩

private lemma polynomial_rings_eq_zero_of_ideal_lem (I q : Ideal (𝓞 K)) (h : ¬ I ≤ q) :
    Multiset.count q (normalizedFactors I) = 0 := by
  by_cases hI : I = ⊥
  · exact absurd (hI ▸ bot_le) h
  exact Multiset.count_eq_zero.mpr fun hq => h (polynomial_rings_le_of_ideal_lem_2 I q hI hq).2

private lemma polynomial_rings_eq_of_ideal_lem_18 (X Y : Ideal (𝓞 K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (h : ∀ q : Ideal (𝓞 K), q.IsMaximal →
      Multiset.count q (normalizedFactors X) = Multiset.count q (normalizedFactors Y)) :
    X = Y := by
  have submodule_le_lem_172 : normalizedFactors X = normalizedFactors Y := by
    ext q
    by_cases hq : q.IsMaximal
    · exact h q hq
    · rw [Multiset.count_eq_zero.mpr (fun hm => hq (polynomial_rings_le_of_ideal_lem_2 X q hX hm).1),
        Multiset.count_eq_zero.mpr (fun hm => hq (polynomial_rings_le_of_ideal_lem_2 Y q hY hm).1)]
  rw [← Ideal.prod_normalizedFactors_eq_self hX, ← Ideal.prod_normalizedFactors_eq_self hY, submodule_le_lem_172]

private lemma mvpoly_poly_sum_eq_lem_44 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ A B : Ideal (𝓞 K), I = A * B ∧ LinearRecurrenceNs148 K S A ∧ IsIdealIdealLePred2 K S B := by
  have key : ∀ N : Multiset (Ideal (𝓞 K)), N ≤ normalizedFactors I → ∀ Q : Ideal (𝓞 K),
      Q.IsMaximal → N.prod ≤ Q → ∃ a ∈ N, a = Q := by
    intro N hN Q hQ hle
    have hIN : I ≤ N.prod := by
      apply Ideal.le_of_dvd
      calc N.prod ∣ (normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hN
        _ = I := Ideal.prod_normalizedFactors_eq_self hI
    have h_ne_zero_hyp_604 : Q ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIN.trans hle))
    have hpr : Prime Q := Ideal.prime_of_isPrime h_ne_zero_hyp_604 hQ.isPrime
    obtain ⟨a, ha, hQa⟩ := hpr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
    refine ⟨a, ha, ?_⟩
    exact (polynomial_rings_le_of_ideal_lem_2 I a hI (Multiset.mem_of_le hN ha)).1.eq_of_le hQ.ne_top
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
private lemma ideal_ne_lem_28 (A B : Ideal (𝓞 K)) (h : A * B ≠ ⊥) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor <;> rintro rfl <;> simp at h

private lemma polynomial_rings_mem_of_ideal_lem_12 (S : Finset (Ideal (𝓞 K))) (I A B : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (h_step_hyp_34416 : I = A * B) (hA : LinearRecurrenceNs148 K S A) (hB : IsIdealIdealLePred2 K S B) (q : Ideal (𝓞 K))
    (hq : q.IsMaximal) :
    Multiset.count q (normalizedFactors B) =
      if q ∈ S then 0 else Multiset.count q (normalizedFactors I) := by
  obtain ⟨h_ne_zero_hyp_1368, hB0⟩ := ideal_ne_lem_28 A B (h_step_hyp_34416 ▸ hI)
  split_ifs with h_mem_hyp_2486
  · exact polynomial_rings_eq_zero_of_ideal_lem B q (hB q h_mem_hyp_2486)
  · rw [h_step_hyp_34416, normalizedFactors_mul h_ne_zero_hyp_1368 hB0, Multiset.count_add,
      polynomial_rings_eq_zero_of_ideal_lem A q (fun h => h_mem_hyp_2486 (hA q hq h)), zero_add]

private lemma polynomial_rings_mem_of_ideal_lem_2 (S : Finset (Ideal (𝓞 K))) (k : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K m p ≤ k) (z : 𝓞 K) (hz : ∀ p ∈ S, z ∈ p ^ k) :
    z ∈ m := by
  by_cases h_step_hyp_21172 : z = 0
  · rw [h_step_hyp_21172]; exact m.zero_mem
  have hs0 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hm hs0, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors m
  · obtain ⟨hqm, matrix_linear_iff_lem_194⟩ := polynomial_rings_le_of_ideal_lem_2 m q hm hq
    have h_mem_hyp_2486 := hsupp q hqm matrix_linear_iff_lem_194
    have hirr : Irreducible q := (prime_of_normalized_factor q hq).irreducible
    have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
    have hdvd : q ^ k ∣ Ideal.span {z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hz q h_mem_hyp_2486))
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k polynomial_rings_eq_lem_1442) hs0).mp hdvd
    have hc := Multiset.count_le_of_le q hle
    rw [normalizedFactors_of_irreducible_pow hirr, normalize_eq, Multiset.count_replicate_self] at hc
    exact (hk q h_mem_hyp_2486).trans hc
  · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _

end Aux


variable {K : Type} [Field K] [NumberField K]

theorem core_arithmetic_eq_of_ideal_prime_lem_2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (polynomial_rings_eq_lem_148 : ArtinGaloisNs1706.WittSubspaceNs1036.IsIdealIdealExistsPred12 K (· ∈ S)) (d : ZetaLSeriesNs6 K) (h_eq_hyp_6764 : d.inf_place_fld = ∅)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K d.modulus p ≤ k)
    (hd : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I d.modulus → d.toFun I ^ n = 1) :
    ∃ θ : Kˣ ⧸ idealIdealDef_18 K n S k →* ℂˣ, ∀ ρ : Ideal (𝓞 K) → Kˣ ⧸ idealIdealDef_18 K n S k,
      IsIdealPropPred2 K n S k ρ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsIdealIdealLePred2 K S I → (θ (ρ I) : ℂ) = d.toFun I := by
  classical
  obtain ⟨δ, hδ⟩ := ideal_eq_lem_332 d S hS hsupp
  have hcop : ∀ B : Ideal (𝓞 K), IsIdealIdealLePred2 K S B → IsCoprime B d.modulus := by
    intro B hB
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hB Q (hsupp Q hQ (le_sup_right.trans hle)) (le_sup_left.trans hle)
  have coeff_ne_zero_of_val_lem : ∀ x : 𝓞 K, x ≠ 0 → (x : K) ≠ 0 := fun x hx => RingOfIntegers.coe_ne_zero_iff.mpr hx
  have h_mem_hyp_2074 : ∀ x : 𝓞 K, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have matrix_linear_exists_lem_288 : ∀ x : 𝓞 K, (∀ p ∈ S, x ∉ p) → IsIdealIdealLePred2 K S (Ideal.span {x}) :=
    fun x hx p hp h => hx p hp ((Ideal.span_singleton_le_iff_mem _).mp h)
  have h_eq_hyp_7502 : ∀ v : Kˣ, ∃ r s : 𝓞 K, ∃ (hr : r ≠ 0) (hs : s ≠ 0),
      v = Units.mk0 (r : K) (coeff_ne_zero_of_val_lem r hr) * (Units.mk0 (s : K) (coeff_ne_zero_of_val_lem s hs))⁻¹ ∧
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
    rw [eq_mul_inv_iff_mul_eq₀ (coeff_ne_zero_of_val_lem _ hs)]
    exact h
  have zmodDef_48 : ∀ (x : 𝓞 K) (hx : x ≠ 0), ∃ B : Ideal (𝓞 K), IsIdealIdealLePred2 K S B ∧ B ≠ ⊥ ∧
      (∃ A, Ideal.span {x} = A * B ∧ LinearRecurrenceNs148 K S A) ∧
        (δ (Units.mk0 (x : K) (coeff_ne_zero_of_val_lem x hx)) : ℂ) = d.toFun B := by
    intro x hx
    obtain ⟨A, B, hAB, hA, hB⟩ := mvpoly_poly_sum_eq_lem_44 S hS _ (h_mem_hyp_2074 x hx)
    exact ⟨B, hB, (ideal_ne_lem_28 A B (hAB ▸ h_mem_hyp_2074 x hx)).2, ⟨A, hAB, hA⟩,
      hδ x _ A B rfl hAB hA hB⟩
  have det_exists_lem_30 : idealIdealDef_18 K n S k ≤ δ.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro u ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      have deriv_coeff_nat_deg_le_lem_6 : ∀ (x : 𝓞 K) (hx : x ≠ 0), δ (Units.mk0 (x : K) (coeff_ne_zero_of_val_lem x hx)) ^ n = 1 := by
        intro x hx
        obtain ⟨B, hB, hB0, -, core_arithmetic_eq_lem_15176⟩ := zmodDef_48 x hx
        ext
        rw [Units.val_pow_eq_pow_val, core_arithmetic_eq_lem_15176, Units.val_one]
        exact hd B hB0 (hcop B hB)
      obtain ⟨r, s, hr, hs, core_arithmetic_eq_lem_15176, -⟩ := h_eq_hyp_7502 v
      rw [powMonoidHom_apply, map_pow, core_arithmetic_eq_lem_15176, map_mul, map_inv, mul_pow, inv_pow, deriv_coeff_nat_deg_le_lem_6 r hr,
        deriv_coeff_nat_deg_le_lem_6 s hs, inv_one, mul_one]
    · intro γ hγ
      rw [MonoidHom.mem_ker]
      have h_zmod_eq_zero_hyp_2 : ∀ p ∈ S, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (γ : K) * (y : K) = (x : K) ∧
          x - y ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        unfold idealIdealDef_50 at hγ
        rw [Subgroup.mem_iInf] at hγ
        exact (ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_mem_of_ideal_prime_lem_12 p k γ).mp (Subgroup.mem_iInf.mp (hγ p) hp)
      choose! IsSchemesCurvesNeZeroPred6 core_arithmetic_prop_lem_288 hxf hyf h_step_hyp_27280 h_step_hyp_32564 using h_zmod_eq_zero_hyp_2
      obtain ⟨s, hs0, hsS, w, hw⟩ : ∃ s : 𝓞 K, s ≠ 0 ∧ (∀ p ∈ S, s ∉ p) ∧
          ∃ w : 𝓞 K, (s : K) * (γ : K) = (w : K) := by
        by_cases h_sum_hyp_216 : S = ∅
        · obtain ⟨r, s, hr, hs, -, hrs⟩ := h_eq_hyp_7502 γ
          exact ⟨s, hs, by simp [h_sum_hyp_216], r, by rw [mul_comm]; exact hrs⟩
        · let D : Ideal (𝓞 K) := Ideal.span {t | ∃ p ∈ S, t = core_arithmetic_prop_lem_288 p}
          have hD : ∀ t ∈ D, ∃ w : 𝓞 K, (t : K) * (γ : K) = (w : K) := by
            intro t ht
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨p, hp, rfl⟩ := ht
              exact ⟨IsSchemesCurvesNeZeroPred6 p, by rw [mul_comm]; exact h_step_hyp_27280 p hp⟩
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨coreArithmeticDef_1110, hwa⟩ := ha
              obtain ⟨IsFinrankHasSumSumExistsPred, hwb⟩ := hb
              refine ⟨coreArithmeticDef_1110 + IsFinrankHasSumSumExistsPred, ?_⟩
              rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add,
                map_add, add_mul]
              exact congrArg₂ (· + ·) hwa hwb
            | smul c a _ ha =>
              obtain ⟨coreArithmeticDef_1110, hwa⟩ := ha
              refine ⟨c * coreArithmeticDef_1110, ?_⟩
              rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
                map_mul, map_mul, mul_assoc]
              exact congrArg _ hwa
          have h_step_hyp_15138 : ∀ p ∈ S, IsCoprime D p := by
            intro p hp
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h
            have heq := (hS p hp).eq_of_le h le_sup_right
            have hmem : core_arithmetic_prop_lem_288 p ∈ D ⊔ p := Ideal.mem_sup_left (Ideal.subset_span ⟨p, hp, rfl⟩)
            rw [← heq] at hmem
            exact hyf p hp hmem
          have hcp : IsCoprime D (∏ p ∈ S, p) := IsCoprime.prod_right h_step_hyp_15138
          rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcp
          obtain ⟨s, h_eq_hyp_5872, t, ht, hst⟩ := hcp
          have hsS : ∀ p ∈ S, s ∉ p := by
            intro p hp mvpoly_poly_submodule_exists_lem_6
            have htp : t ∈ p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp) ht
            exact (hS p hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hst ▸ p.add_mem mvpoly_poly_submodule_exists_lem_6 htp))
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr h_sum_hyp_216
          exact ⟨s, fun h => hsS p0 hp0 (h ▸ p0.zero_mem), hsS, hD s h_eq_hyp_5872⟩
      have hr0 : w ≠ 0 := by
        rintro rfl
        have h0 : ((0 : 𝓞 K) : K) = 0 := map_zero _
        rw [h0, mul_eq_zero] at hw
        exact hw.elim (coeff_ne_zero_of_val_lem s hs0) γ.ne_zero
      have hwy : ∀ p ∈ S, w * core_arithmetic_prop_lem_288 p = s * IsSchemesCurvesNeZeroPred6 p := by
        intro p hp
        have h1 := h_step_hyp_27280 p hp
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_mul]
        linear_combination (-((core_arithmetic_prop_lem_288 p : 𝓞 K) : K)) * hw + (s : K) * h1
      have hrS : ∀ p ∈ S, w ∉ p := by
        intro p hp hwp
        have := (hS p hp).isPrime
        have h2 : s * IsSchemesCurvesNeZeroPred6 p ∈ p := hwy p hp ▸ p.mul_mem_right _ hwp
        rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h | h
        exacts [hsS p hp h, hxf p hp h]
      have h_mem_hyp_2978 : ∀ p ∈ S, w - s ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        have h1 : (w - s) * core_arithmetic_prop_lem_288 p ∈ p ^ k := by
          have e : (w - s) * core_arithmetic_prop_lem_288 p = s * (IsSchemesCurvesNeZeroPred6 p - core_arithmetic_prop_lem_288 p) := by
            rw [sub_mul, hwy p hp]; ring
          rw [e]; exact Ideal.mul_mem_left _ _ (h_step_hyp_32564 p hp)
        rcases Ideal.IsPrime.mem_pow_mul p h1 with h | h
        exacts [h, absurd h (hyf p hp)]
      have h_lt_hyp_1256 : w - s ∈ d.modulus :=
        polynomial_rings_mem_of_ideal_lem_2 S k d.modulus d.val_fld_6644 hsupp hk _ h_mem_hyp_2978
      obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 K, a ≠ 0 ∧ s * a - 1 ∈ d.modulus := by
        have hc := hcop _ (matrix_linear_exists_lem_288 s hsS)
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hc
        obtain ⟨core_arithmetic_le_lem_1694, hy1, y2, hy2, hy⟩ := hc
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
        have hsa : s * a - 1 ∈ d.modulus := by
          have e : s * a - 1 = -y2 := by linear_combination hy
          rw [e]; exact d.modulus.neg_mem hy2
        by_cases ha0 : a = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (1 : 𝓞 K) ∈ d.modulus := by simpa [ha0] using d.modulus.neg_mem hsa
          rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
        · exact ⟨a, ha0, hsa⟩
      have mvpoly_poly_tot_deg_le_lem_206 : ∀ x : 𝓞 K, x ≠ 0 → x * a - 1 ∈ d.modulus →
          d.toFun (Ideal.span {x}) * d.toFun (Ideal.span {a}) = 1 := by
        intro x hx hxa
        rw [← d.map_mul, Ideal.span_singleton_mul_span_singleton,
          d.map_span _ (mul_ne_zero hx ha0) hxa, h_eq_hyp_6764, Finset.prod_empty]
      have hwa : w * a - 1 ∈ d.modulus := by
        have e : w * a - 1 = (w - s) * a + (s * a - 1) := by ring
        rw [e]; exact d.modulus.add_mem (d.modulus.mul_mem_right _ h_lt_hyp_1256) ha
      have h1 := mvpoly_poly_tot_deg_le_lem_206 w hr0 hwa
      have h2 := mvpoly_poly_tot_deg_le_lem_206 s hs0 ha
      have hda : d.toFun (Ideal.span {a}) ≠ 0 := fun h => by
        rw [h, mul_zero] at h2; exact zero_ne_one h2
      have heq : d.toFun (Ideal.span {w}) = d.toFun (Ideal.span {s}) :=
        mul_right_cancel₀ hda (h1.trans h2.symm)
      have h_step_hyp_14206 : ∀ (x : 𝓞 K) (hx : x ≠ 0), (∀ p ∈ S, x ∉ p) →
          (δ (Units.mk0 (x : K) (coeff_ne_zero_of_val_lem x hx)) : ℂ) = d.toFun (Ideal.span {x}) := by
        intro x hx hxS
        refine hδ x _ ⊤ _ rfl (by rw [Ideal.top_mul]) ?_ (matrix_linear_exists_lem_288 x hxS)
        intro Q hQ hle
        exact (hQ.ne_top (top_le_iff.mp hle)).elim
      have hγ' : γ = Units.mk0 (w : K) (coeff_ne_zero_of_val_lem w hr0) * (Units.mk0 (s : K) (coeff_ne_zero_of_val_lem s hs0))⁻¹ := by
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [eq_mul_inv_iff_mul_eq₀ (coeff_ne_zero_of_val_lem s hs0), mul_comm]
        exact hw
      rw [hγ', map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_step_hyp_14206 w hr0 hrS, h_step_hyp_14206 s hs0 hsS, heq]
    · intro u hu
      rw [MonoidHom.mem_ker]
      obtain ⟨r, s, hr, hs, core_arithmetic_eq_lem_15176, hrs⟩ := h_eq_hyp_7502 u
      obtain ⟨CoreArithmeticNs3758, h_subset_hyp_210, h_le_hyp_812, ⟨ArtinGaloisNs1916, h_le_hyp_10564, h_step_hyp_28524⟩, h_step_hyp_868⟩ := zmodDef_48 r hr
      obtain ⟨ComplexAnalyticNs18, hBs, h_le_hyp_7732, ⟨As, h_le_hyp_9382, hAs⟩, hvs⟩ := zmodDef_48 s hs
      have hB : CoreArithmeticNs3758 = ComplexAnalyticNs18 := by
        apply polynomial_rings_eq_of_ideal_lem_18 CoreArithmeticNs3758 ComplexAnalyticNs18 h_le_hyp_812 h_le_hyp_7732
        intro q hq
        rw [polynomial_rings_mem_of_ideal_lem_12 S _ ArtinGaloisNs1916 CoreArithmeticNs3758 (h_mem_hyp_2074 r hr) h_le_hyp_10564 h_step_hyp_28524 h_subset_hyp_210 q hq,
          polynomial_rings_mem_of_ideal_lem_12 S _ As ComplexAnalyticNs18 (h_mem_hyp_2074 s hs) h_le_hyp_9382 hAs hBs q hq]
        split_ifs with h_mem_hyp_2486
        · rfl
        · have h_eq_hyp_3954 : u ∈ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K q 0 := by
            unfold ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 at hu
            rw [Subgroup.mem_iInf] at hu
            exact Subgroup.mem_iInf.mp (hu q) ⟨hq, h_mem_hyp_2486⟩
          have := hq.isPrime
          obtain ⟨x, y, hx, hy, hxy, -⟩ := (ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_mem_of_ideal_prime_lem_12 q 0 u).mp h_eq_hyp_3954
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
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (h_mem_hyp_2074 r hr) (h_mem_hyp_2074 y hy0),
            UniqueFactorizationMonoid.normalizedFactors_mul (h_mem_hyp_2074 s hs) (h_mem_hyp_2074 x hx0),
            Multiset.count_add, Multiset.count_add,
            polynomial_rings_eq_zero_of_ideal_lem (Ideal.span {y}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            polynomial_rings_eq_zero_of_ideal_lem (Ideal.span {x}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            add_zero, add_zero] at h
          exact h
      rw [core_arithmetic_eq_lem_15176, map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_step_hyp_868, hvs, hB]
  refine ⟨QuotientGroup.lift _ δ det_exists_lem_30, ?_⟩
  intro ρ hρ I hI hIS
  obtain ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, hab, h_step_hyp_21432⟩ := polynomial_rings_eq_lem_148 I hI
  have hu : ((Units.mk0 (b : K) (coeff_ne_zero_of_val_lem b hb) * (Units.mk0 (a : K) (coeff_ne_zero_of_val_lem a ha))⁻¹ : Kˣ) : K) *
      (a : K) = b := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel_right₀ (coeff_ne_zero_of_val_lem a ha) _
  rw [hρ I J a b _ hI matrix_eq_zero_lem_168 ha h_step_hyp_21432 hab hu, QuotientGroup.lift_mk, map_mul, map_inv]
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998, h_step_hyp_9340, ⟨IsPrimeValExistsPred4, h_step_hyp_56048, hAa⟩, hva⟩ := zmodDef_48 a ha
  obtain ⟨matrixDetMatrixDef_18, h_step_hyp_18248, h_step_hyp_23324, ⟨Ab, h_step_hyp_42586, h_log_hyp_526⟩, hvb⟩ := zmodDef_48 b hb
  have hBI : MatrixLinearNs1932 * I = matrixDetMatrixDef_18 := by
    apply polynomial_rings_eq_of_ideal_lem_18 _ _ (fun h => (Ideal.mul_eq_bot.mp h).elim h_step_hyp_9340 hI) h_step_hyp_23324
    intro q hq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul h_step_hyp_9340 hI, Multiset.count_add,
      polynomial_rings_mem_of_ideal_lem_12 S _ IsPrimeValExistsPred4 MatrixLinearNs1932 (h_mem_hyp_2074 a ha) h_step_hyp_56048 hAa h_step_hyp_42998 q hq,
      polynomial_rings_mem_of_ideal_lem_12 S _ Ab matrixDetMatrixDef_18 (h_mem_hyp_2074 b hb) h_step_hyp_42586 h_log_hyp_526 h_step_hyp_18248 q hq]
    split_ifs with h_mem_hyp_2486
    · rw [polynomial_rings_eq_zero_of_ideal_lem I q (hIS q h_mem_hyp_2486)]
    · have h := congrArg (fun X => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors X)) hab
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (h_mem_hyp_2074 a ha) hI,
        UniqueFactorizationMonoid.normalizedFactors_mul (h_mem_hyp_2074 b hb) matrix_eq_zero_lem_168, Multiset.count_add,
        Multiset.count_add, polynomial_rings_eq_zero_of_ideal_lem J q (fun h => h_mem_hyp_2486 (h_step_hyp_21432 q hq h)), add_zero] at h
      exact h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hvb, hva, ← hBI, d.map_mul]
  have hda : d.toFun MatrixLinearNs1932 ≠ 0 := fun h => ((d.eq_zero_iff MatrixLinearNs1932 h_step_hyp_9340).mp h) (hcop MatrixLinearNs1932 h_step_hyp_42998)
  rw [mul_comm (d.toFun MatrixLinearNs1932), mul_assoc, mul_inv_cancel₀ hda, mul_one]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
