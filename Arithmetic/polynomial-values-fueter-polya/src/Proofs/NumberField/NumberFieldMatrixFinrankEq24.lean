module
public import Proofs.NumberField.NumberFieldMatrixFinrankLe16
public import Proofs.NumberField.NumberFieldMatrixExpLe
public import Proofs.NumberField.NumberFieldPolyMatrixEqZero4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma eq_of_ideal_coprime_lem {R : Type*} [CommRing R] {I : Ideal R} {l l' : ℕ}
    (hc : Nat.Coprime l l') (h : (l : R) ∈ I) (h' : (l' : R) ∈ I) : I = ⊤ := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom R)
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma aux_sym_602 {A B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)]

private lemma log_le_lem_133 {d : ℝ} (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma card_comap_eq_of_ideal_lem {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) {l : ℕ} (hl : l.Prime) (hI : Nat.card (S ⧸ I) = l) (aux_sym_5952 : I.comap f ≠ ⊤) :
    Nat.card (R ⧸ I.comap f) = l := by
  have hg : Function.Injective (Ideal.quotientMap I f le_rfl) := Ideal.quotientMap_injective
  have hd : Nat.card (R ⧸ I.comap f) ∣ l := by
    rw [← hI, Nat.card_congr (AddMonoidHom.ofInjective (f := (Ideal.quotientMap I f le_rfl).toAddMonoidHom) hg).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  rcases (Nat.dvd_prime hl).1 hd with h1 | h1
  · exact absurd (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h1).1) aux_sym_5952
  · exact h1

private lemma card_lem_24 {F : Type*} [Field F] [Fintype F] (ω : F)
    (aux_sym_10106 : 1 + ω ^ 6 = 0) (h4 : 1 + ω ^ 4 + ω ^ 8 = 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ∣ Fintype.card F - 1 := by
  have h12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 - 1) * aux_sym_10106
  have h_step_2164 : ω ≠ 0 := by
    rintro rfl
    norm_num at h12
  have hdvd : orderOf ω ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have h_step_40982 : ¬ orderOf ω ∣ 6 := fun h => h2 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination aux_sym_10106 - e)
  have h_step_29335 : ¬ orderOf ω ∣ 4 := fun h => h3 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h4 - (ω ^ 4 + 2) * e)
  have h_step_26621 : orderOf ω = 12 := by
    have hle : orderOf ω ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hn : orderOf ω <;> omega
  rw [← h_step_26621]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω h_step_2164)

private lemma finrank_ideal_eq_zero_of_number_field_lem (h_step_15831 : numberFieldFinrankIdealDef_8) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (z : K') (hz : IsPrimitiveRoot z 12)
    (aux_sym_8921 : finrank ℚ K' ≤ 4 * finrank ℚ K)
    (hdisc : |(discr K' : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K)
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, aux_sym_7900 q (x k) = 0 := by
  classical
  choose S hSp h_step_54617 h_step_54115 using fun k => finrank_prime_ne_zero_of_number_field_lem (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_step_18917 : ∀ l ∈ T, l.Prime := by
    intro l hl
    simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with (rfl | rfl) | (((hl | hl) | hl) | hl)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hSp 0 l hl
    · exact hSp 1 l hl
    · exact hSp 2 l hl
    · exact hSp 3 l hl
  have h_step_44630 : 2 ∈ T := by simp [hT]
  have h_step_20833 : 3 ∈ T := by simp [hT]
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdd' : finrank ℚ K ≤ finrank ℚ K' :=
    LinearMap.finrank_le_finrank_of_injective (f := (algebraMap K K').toRatAlgHom.toLinearMap)
      (algebraMap K K').injective
  have h_step_33989 : (finrank ℚ K : ℝ) ≤ finrank ℚ K' := by exact_mod_cast hdd'
  have aux_sym_5417 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have h_step_31346 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K' * (h + 9) := by
    have h_step_23490 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := aux_sym_602 (A := {2, 3}) (B := S 0 ∪ S 1 ∪ S 2 ∪ S 3) aux_sym_5417
    have hu1 := aux_sym_602 (A := S 0 ∪ S 1 ∪ S 2) (B := S 3) aux_sym_5417
    have hu2 := aux_sym_602 (A := S 0 ∪ S 1) (B := S 2) aux_sym_5417
    have hu3 := aux_sym_602 (A := S 0) (B := S 1) aux_sym_5417
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_le_lem_133 aux_sym_1538
    have hK' : 8 * (finrank ℚ K : ℝ) * (h + 9) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
    have h0 := h_step_54115 0
    have h1 := h_step_54115 1
    have h2 := h_step_54115 2
    have h3 := h_step_54115 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_step_10141, hlb, Q, h_step_39640, h_step_28002, h_step_22423⟩ :=
    h_step_15831 K' T (8 * finrank ℚ K' * (h + 9)) h_step_18917 hS0 h_step_31346
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : ∀ (L : Type) [Field L] [NumberField L],
      (((discr L).natAbs : ℕ) : ℝ) = |(discr L : ℝ)| := fun L _ _ => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h_step_3639 : (((discr K').natAbs : ℕ) : ℝ) ≤ (((discr K).natAbs : ℕ) : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    rw [hcast K', hcast K]; exact hdisc
  have hB := log_le_lem_639 (finrank ℚ K) (discr K).natAbs (finrank ℚ K')
    (discr K').natAbs h Module.finrank_pos hD Module.finrank_pos aux_sym_8921 h_step_3639 hh
  rw [hcast K] at hB
  have h_step_50404 : (l : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have aux_sym_7560 : l ≠ 2 := fun e => h_step_10141 (e ▸ h_step_44630)
  have h_step_27671 : l ≠ 3 := fun e => h_step_10141 (e ▸ h_step_20833)
  have h_step_20083 : 5 ≤ l := by
    by_contra hlt
    have h_step_7046 := hl.two_le
    interval_cases l
    · exact aux_sym_7560 rfl
    · exact h_step_27671 rfl
    · exact absurd hl (by norm_num)
  by_cases aux_sym_2101 : l = p
  · left
    rw [← aux_sym_2101]
    exact h_step_50404
  right
  have h_step_36830 : Q ≠ ⊤ := h_step_39640.ne_top
  have h_step_52983 : Nat.card (𝓞 K' ⧸ Q) = l := by
    rw [← h_step_22423, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K' ⧸ Q) := Nat.finite_of_card_ne_zero (h_step_52983 ▸ hl.ne_zero)
  let : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  have h_step_9216 : Fintype.card (𝓞 K' ⧸ Q) = l := by rw [← Nat.card_eq_fintype_card, h_step_52983]
  have aux_sym_8036 : ∀ n : ℕ, n.Prime → n ≠ l → (n : 𝓞 K' ⧸ Q) ≠ 0 := by
    intro n hn hnl e
    refine h_step_36830 (eq_of_ideal_coprime_lem ((Nat.coprime_primes hl hn).2 (Ne.symm hnl)) h_step_28002 ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])
  let ζ : 𝓞 K' := ⟨z, hz.isIntegral (by norm_num)⟩
  have hζ : IsPrimitiveRoot ζ 12 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K') K') hz
      RingOfIntegers.coe_injective
  have aux_sym_8197 : (1 : 𝓞 K') + ζ ^ 6 = 0 := by
    have h2 : IsPrimitiveRoot (ζ ^ 6) 2 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)
    simpa [Finset.sum_range_succ, add_comm] using h2.geom_sum_eq_zero (by norm_num)
  have aux_sym_755 : (1 : 𝓞 K') + ζ ^ 4 + ζ ^ 8 = 0 := by
    have h3 : IsPrimitiveRoot (ζ ^ 4) 3 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
    have := h3.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  set ω : 𝓞 K' ⧸ Q := Ideal.Quotient.mk Q ζ with hω
  have aux_sym_2362 : 1 + ω ^ 6 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) aux_sym_8197
    simpa [hω] using this
  have aux_sym_9157 : 1 + ω ^ 4 + ω ^ 8 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) aux_sym_755
    simpa [hω] using this
  have f2 : (2 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using aux_sym_8036 2 Nat.prime_two (Ne.symm aux_sym_7560)
  have aux_sym_2616 : (3 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using aux_sym_8036 3 Nat.prime_three (Ne.symm h_step_27671)
  have h12 := card_lem_24 ω aux_sym_2362 aux_sym_9157 f2 aux_sym_2616
  rw [h_step_9216] at h12
  have h_step_12603 : l % 12 = 1 := by omega
  set f : 𝓞 K →+* 𝓞 K' := algebraMap (𝓞 K) (𝓞 K')
  have hlq : ((l : ℕ) : 𝓞 K) ∈ Q.comap f := by
    rw [Ideal.mem_comap, map_natCast]; exact h_step_28002
  have h_step_2305 : Q.comap f ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hlq
    exact hl.ne_zero (by exact_mod_cast hlq)
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.comap f, Ideal.IsPrime.comap f, h_step_2305⟩
  have aux_sym_5980 : Ideal.absNorm q.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact card_comap_eq_of_ideal_lem f Q hl h_step_52983 (Ideal.IsPrime.comap f).ne_top
  refine ⟨l, q, hl, h_step_20083, aux_sym_2101, h_step_12603, h_step_50404, aux_sym_5980, fun k => ?_⟩
  by_contra hk
  obtain ⟨l', h_step_5082, h_step_8146⟩ := h_step_54617 k q hk
  have h_step_20080 := hsub k h_step_5082
  have h_step_36522 : ((l' : ℕ) : 𝓞 K') ∈ Q := by
    have := Ideal.mem_comap.1 h_step_8146
    rwa [map_natCast] at this
  exact h_step_36830 (eq_of_ideal_coprime_lem
    ((Nat.coprime_primes hl (h_step_18917 l' h_step_20080)).2 (fun e => h_step_10141 (e ▸ h_step_20080))) h_step_28002 h_step_36522)

theorem aux_sym_6168 (h_step_15831 : numberFieldFinrankIdealDef_8) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) :
    (p : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ auxDef_7125 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, aux_sym_7900 q (x k) = 0 :=
  finrank_ideal_eq_zero_of_number_field_lem h_step_15831 (IsCyclotomicExtension.zeta 12 K (CyclotomicField 12 K))
    (IsCyclotomicExtension.zeta_spec 12 K _) finrank_le_of_number_field_lem_9.1
    finrank_le_of_number_field_lem_9.2 x hx h hh hsum p

end AuxNs3019
