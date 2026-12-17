import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceIdealEq24
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace37
import Proofs.NumberField.NumberFieldPlaceComplex5
import Proofs.NumberField.NumberFieldPlaceIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceLt5

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem of_ideal_lem_39 {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have aux_sym_989 : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, h_step_31653⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, h_step_31653⟩
    · obtain ⟨ℓ, hℓ, h_step_31653⟩ := hb aux_sym_989 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, h_step_31653⟩

private theorem of_ideal_prime_lem_10 {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (h_step_31653 : (ℓ : S) ∈ P) (h_step_42067 : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ h_step_31653) (P.mul_mem_left _ h_step_42067)

private theorem ideal_prime_mem_of_galois_lem {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : aux_sym_851 K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → AuxNs3766.idealDef_114 K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := AuxNs3766.AuxNs5869.aux_lem_20938 (K := K) (M := K')
  have h_step_12408 : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.aux_sym_10837
  have aux_sym_6804 : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr h_step_12408)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp h_step_5122
    have h_step_40546 : p ∈ R := (hR p).2 ⟨hp, h_step_5122⟩
    obtain ⟨ℓ, hℓ, h_step_20519⟩ :=
      of_ideal_lem_39 p hp.isPrime _ (h_step_12408 p h_step_40546) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h_step_40546) _) aux_sym_6804 hℓ,
      h_step_20519⟩
  · intro v aux_sym_6589
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra aux_sym_8036
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le aux_sym_8036 le_sup_left).symm
    have aux_sym_10642 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, h_step_7147⟩ := of_ideal_lem_39 v.asIdeal v.isPrime _ aux_sym_10642 (Ideal.absNorm_mem _)
    have h_step_20519 := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      of_ideal_prime_lem_10 v.asIdeal v.isPrime ℓ _ h_step_20519.1 h_step_7147 (hle (Ideal.absNorm_mem _))
    exact aux_sym_6589 ℓ (Nat.mem_primeFactors.mpr ⟨h_step_20519.1, dvd_mul_of_dvd_left hdvd _, aux_sym_6804⟩) h_step_20519.2.1

theorem complex_exists_of_ideal_lem (hr : galoisNumberFieldPlaceDef) (hhk : numberFieldComplexDerivDef_4)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : aux_sym_851 K) (c' : aux_sym_851 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → aux_sym_851 K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (AuxNs4586.aux_sym_857 hr χ).toFun I)
    (hp : c'.aux_sym_72) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).aux_sym_72 := by
  classical
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨T, h_step_18917, h_step_2708, h_step_24357⟩ := ideal_prime_mem_of_galois_lem (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (aux_sym_851.aux_sym_62 K').aux_sym_184 n = ∑ χ ∈ AuxNs4586.aux_decl_572 K K', (d χ).aux_sym_184 n := by
    intro n hn
    rw [← sum_eq_of_ideal_complex_lem hr hab c c' hc' d hd T h_step_2708 n hn]
    unfold aux_sym_851.aux_sym_184
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have aux_sym_6640 : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        h_step_24357 v fun ℓ hℓ h_step_37899 => hn ℓ hℓ (by rw [← h]; exact dvd_pow h_step_37899 aux_sym_6640)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => complex_deriv_lem_106 hhk (d χ)
  choose A aux_sym_1012 h_step_19507 h_step_25880 using fun χ : Gal(K'/K) →* ℂˣ => complex_deriv_ne_zero_of_prime_lem (d χ) T h_step_18917
  obtain ⟨A1, aux_sym_6234, h_step_139, h_step_33158⟩ := complex_deriv_ne_zero_of_prime_lem (aux_sym_851.aux_sym_62 K') T h_step_18917
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).aux_sym_184 n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).aux_sym_184) s :=
      (aux_sym_851.aux_sym_3772 (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have aux_sym_5417 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos aux_sym_7560, abs_of_pos (aux_sym_7560.trans_le aux_sym_5417),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) aux_sym_7560 aux_sym_5417
    · rw [norm_zero]
      exact norm_nonneg _
  have aux_sym_8526 : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).aux_sym_184 n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [aux_sym_8036 χ, ↓reduceIte, one_mul]
      exact h_step_25880 χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← aux_sym_851.aux_sym_7032 (K := K') s, h_step_33158 s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have h_step_27471 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (aux_sym_6234.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := h_step_27471.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((aux_sym_1012 χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ AuxNs4586.aux_decl_572 K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← aux_sym_8526 x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact h_step_139 _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end AuxNs288.AuxNs3937
