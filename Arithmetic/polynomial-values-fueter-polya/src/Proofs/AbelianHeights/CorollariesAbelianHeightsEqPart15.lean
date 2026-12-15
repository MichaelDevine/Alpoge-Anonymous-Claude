module
public import Proofs.AbelianHeights.CorollariesIdealNormIdealPart3
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart7
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart20

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma abelian_heights_eq_of_ideal_coprime_lem {R : Type*} [CommRing R] {I : Ideal R} {l l' : ℕ}
    (hc : Nat.Coprime l l') (h : (l : R) ∈ I) (h' : (l' : R) ∈ I) : I = ⊤ := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom R)
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma sum_le_lem_60 {A B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)]

private lemma log_le_lem_260 {d : ℝ} (hd : 1 ≤ d) :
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
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma card_eq_of_ideal_prime_lem_2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) {l : ℕ} (hl : l.Prime) (hI : Nat.card (S ⧸ I) = l) (matrix_eq_zero_lem_168 : I.comap f ≠ ⊤) :
    Nat.card (R ⧸ I.comap f) = l := by
  have hg : Function.Injective (Ideal.quotientMap I f le_rfl) := Ideal.quotientMap_injective
  have hd : Nat.card (R ⧸ I.comap f) ∣ l := by
    rw [← hI, Nat.card_congr (AddMonoidHom.ofInjective (f := (Ideal.quotientMap I f le_rfl).toAddMonoidHom) hg).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  rcases (Nat.dvd_prime hl).1 hd with h1 | h1
  · exact absurd (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h1).1) matrix_eq_zero_lem_168
  · exact h1

private lemma card_dvd_lem_2 {F : Type*} [Field F] [Fintype F] (ω : F)
    (core_arithmetic_eq_lem_23628 : 1 + ω ^ 6 = 0) (h4 : 1 + ω ^ 4 + ω ^ 8 = 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ∣ Fintype.card F - 1 := by
  have h12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 - 1) * core_arithmetic_eq_lem_23628
  have h_step_hyp_2520 : ω ≠ 0 := by
    rintro rfl
    norm_num at h12
  have hdvd : orderOf ω ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have h_le_hyp_11416 : ¬ orderOf ω ∣ 6 := fun h => h2 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination core_arithmetic_eq_lem_23628 - e)
  have h_le_hyp_8176 : ¬ orderOf ω ∣ 4 := fun h => h3 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h4 - (ω ^ 4 + 2) * e)
  have h_step_hyp_30152 : orderOf ω = 12 := by
    have hle : orderOf ω ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hn : orderOf ω <;> omega
  rw [← h_step_hyp_30152]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω h_step_hyp_2520)

private lemma discr_finrank_abs_exists_lem_2 (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (z : K') (hz : IsPrimitiveRoot z 12)
    (IsPolyCoeffNatDegLePred6 : finrank ℚ K' ≤ 4 * finrank ℚ K)
    (hdisc : |(discr K' : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K)
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, valPrimeSpectrumDef_6 q (x k) = 0 := by
  classical
  choose S hSp h_eq_hyp_9568 h_mem_hyp_4196 using fun k => prime_spectrum_ideal_finrank_exists_lem_2 (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_prime_mem_hyp_6 : ∀ l ∈ T, l.Prime := by
    intro l hl
    simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with (rfl | rfl) | (((hl | hl) | hl) | hl)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hSp 0 l hl
    · exact hSp 1 l hl
    · exact hSp 2 l hl
    · exact hSp 3 l hl
  have h_step_hyp_50432 : 2 ∈ T := by simp [hT]
  have h_le_hyp_5804 : 3 ∈ T := by simp [hT]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdd' : finrank ℚ K ≤ finrank ℚ K' :=
    LinearMap.finrank_le_finrank_of_injective (f := (algebraMap K K').toRatAlgHom.toLinearMap)
      (algebraMap K K').injective
  have h_finrank_le_hyp_104 : (finrank ℚ K : ℝ) ≤ finrank ℚ K' := by exact_mod_cast hdd'
  have diff_on_diff_exists_lem_8 : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have h_eq_hyp_5438 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K' * (h + 9) := by
    have h_sum_mem_hyp_66 : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_le_lem_60 (A := {2, 3}) (B := S 0 ∪ S 1 ∪ S 2 ∪ S 3) diff_on_diff_exists_lem_8
    have hu1 := sum_le_lem_60 (A := S 0 ∪ S 1 ∪ S 2) (B := S 3) diff_on_diff_exists_lem_8
    have hu2 := sum_le_lem_60 (A := S 0 ∪ S 1) (B := S 2) diff_on_diff_exists_lem_8
    have hu3 := sum_le_lem_60 (A := S 0) (B := S 1) diff_on_diff_exists_lem_8
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_le_lem_260 core_arithmetic_eq_lem_3242
    have hK' : 8 * (finrank ℚ K : ℝ) * (h + 9) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
    have h0 := h_mem_hyp_4196 0
    have h1 := h_mem_hyp_4196 1
    have h2 := h_mem_hyp_4196 2
    have h3 := h_mem_hyp_4196 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_norm_hyp_30, hlb, Q, h_step_hyp_44898, h_le_hyp_7830, h_nat_deg_hyp_20⟩ :=
    h_eq_hyp_2758 K' T (8 * finrank ℚ K' * (h + 9)) h_prime_mem_hyp_6 hS0 h_eq_hyp_5438
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : ∀ (L : Type) [Field L] [NumberField L],
      (((discr L).natAbs : ℕ) : ℝ) = |(discr L : ℝ)| := fun L _ _ => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h_eq_hyp_594 : (((discr K').natAbs : ℕ) : ℝ) ≤ (((discr K).natAbs : ℕ) : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    rw [hcast K', hcast K]; exact hdisc
  have hB := log_le_lem_1182 (finrank ℚ K) (discr K).natAbs (finrank ℚ K')
    (discr K').natAbs h Module.finrank_pos hD Module.finrank_pos IsPolyCoeffNatDegLePred6 h_eq_hyp_594 hh
  rw [hcast K] at hB
  have h_log_le_hyp_1098 : (l : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : l ≠ 2 := fun e => h_norm_hyp_30 (e ▸ h_step_hyp_50432)
  have h_log_le_hyp_540 : l ≠ 3 := fun e => h_norm_hyp_30 (e ▸ h_le_hyp_5804)
  have h_mem_hyp_1610 : 5 ≤ l := by
    by_contra hlt
    have h_ne_zero_hyp_236 := hl.two_le
    interval_cases l
    · exact polynomial_rings_mem_of_mvpoly_poly_lem_170 rfl
    · exact h_log_le_hyp_540 rfl
    · exact absurd hl (by norm_num)
  by_cases combinatorics_graph_ne_zero_lem_98 : l = p
  · left
    rw [← combinatorics_graph_ne_zero_lem_98]
    exact h_log_le_hyp_1098
  right
  have h_ne_hyp_302 : Q ≠ ⊤ := h_step_hyp_44898.ne_top
  have h_card_hyp_172 : Nat.card (𝓞 K' ⧸ Q) = l := by
    rw [← h_nat_deg_hyp_20, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K' ⧸ Q) := Nat.finite_of_card_ne_zero (h_card_hyp_172 ▸ hl.ne_zero)
  let : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  have h_card_le_hyp_56 : Fintype.card (𝓞 K' ⧸ Q) = l := by rw [← Nat.card_eq_fintype_card, h_card_hyp_172]
  have coeff_ne_zero_of_val_lem : ∀ n : ℕ, n.Prime → n ≠ l → (n : 𝓞 K' ⧸ Q) ≠ 0 := by
    intro n hn hnl e
    refine h_ne_hyp_302 (abelian_heights_eq_of_ideal_coprime_lem ((Nat.coprime_primes hl hn).2 (Ne.symm hnl)) h_le_hyp_7830 ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])
  let ζ : 𝓞 K' := ⟨z, hz.isIntegral (by norm_num)⟩
  have hζ : IsPrimitiveRoot ζ 12 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K') K') hz
      RingOfIntegers.coe_injective
  have core_arithmetic_eq_lem_18972 : (1 : 𝓞 K') + ζ ^ 6 = 0 := by
    have h2 : IsPrimitiveRoot (ζ ^ 6) 2 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)
    simpa [Finset.sum_range_succ, add_comm] using h2.geom_sum_eq_zero (by norm_num)
  have matrix_linear_eq_lem_662 : (1 : 𝓞 K') + ζ ^ 4 + ζ ^ 8 = 0 := by
    have h3 : IsPrimitiveRoot (ζ ^ 4) 3 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
    have := h3.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  set ω : 𝓞 K' ⧸ Q := Ideal.Quotient.mk Q ζ with hω
  have linear_recurrence_iff_lem_14 : 1 + ω ^ 6 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) core_arithmetic_eq_lem_18972
    simpa [hω] using this
  have linear_recurrence_eq_lem_836 : 1 + ω ^ 4 + ω ^ 8 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) matrix_linear_eq_lem_662
    simpa [hω] using this
  have f2 : (2 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using coeff_ne_zero_of_val_lem 2 Nat.prime_two (Ne.symm polynomial_rings_mem_of_mvpoly_poly_lem_170)
  have linear_recurrence_eq_lem_228 : (3 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using coeff_ne_zero_of_val_lem 3 Nat.prime_three (Ne.symm h_log_le_hyp_540)
  have h12 := card_dvd_lem_2 ω linear_recurrence_iff_lem_14 linear_recurrence_eq_lem_836 f2 linear_recurrence_eq_lem_228
  rw [h_card_le_hyp_56] at h12
  have h_log_le_hyp_244 : l % 12 = 1 := by omega
  set f : 𝓞 K →+* 𝓞 K' := algebraMap (𝓞 K) (𝓞 K')
  have hlq : ((l : ℕ) : 𝓞 K) ∈ Q.comap f := by
    rw [Ideal.mem_comap, map_natCast]; exact h_le_hyp_7830
  have h_ne_hyp_18 : Q.comap f ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hlq
    exact hl.ne_zero (by exact_mod_cast hlq)
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.comap f, Ideal.IsPrime.comap f, h_ne_hyp_18⟩
  have matrix_linear_lt_lem_254 : Ideal.absNorm q.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact card_eq_of_ideal_prime_lem_2 f Q hl h_card_hyp_172 (Ideal.IsPrime.comap f).ne_top
  refine ⟨l, q, hl, h_mem_hyp_1610, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_244, h_log_le_hyp_1098, matrix_linear_lt_lem_254, fun k => ?_⟩
  by_contra hk
  obtain ⟨l', h_mem_hyp_442, h_step_hyp_9266⟩ := h_eq_hyp_9568 k q hk
  have h_mem_hyp_1608 := hsub k h_mem_hyp_442
  have h_mem_hyp_2820 : ((l' : ℕ) : 𝓞 K') ∈ Q := by
    have := Ideal.mem_comap.1 h_step_hyp_9266
    rwa [map_natCast] at this
  exact h_ne_hyp_302 (abelian_heights_eq_of_ideal_coprime_lem
    ((Nat.coprime_primes hl (h_prime_mem_hyp_6 l' h_mem_hyp_1608)).2 (fun e => h_norm_hyp_30 (e ▸ h_mem_hyp_1608))) h_le_hyp_7830 h_mem_hyp_2820)

theorem prime_spectrum_ideal_norm_exists_of_log_sum_lem_2 (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) :
    (p : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, valPrimeSpectrumDef_6 q (x k) = 0 :=
  discr_finrank_abs_exists_lem_2 h_eq_hyp_2758 (IsCyclotomicExtension.zeta 12 K (CyclotomicField 12 K))
    (IsCyclotomicExtension.zeta_spec 12 K _) discr_finrank_abs_le_lem_8.1
    discr_finrank_abs_le_lem_8.2 x hx h hh hsum p

end Corollaries
