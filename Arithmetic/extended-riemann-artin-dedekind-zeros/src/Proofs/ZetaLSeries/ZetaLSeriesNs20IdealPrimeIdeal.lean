module

public import Proofs.ZetaLSeries.ArtinDedekindLSeriesZetaLseriesLt
public import Proofs.ZetaLSeries.AnalyticZeroFreeIdealEq130
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealPrimeIdeal

@[expose] public section

namespace ArtinDedekindLSeries.ZetaLSeriesNs20

open Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
noncomputable def IsIdealPrimeIdealExistsPred (F : Ideal (𝓞 K) →* ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, AnalyticZeroFree.primeInjIdealDef K P.1 = p then
    F h.choose.1
  else 0

theorem zeta_lseries_eq_of_ideal_prime_lem_6 (F : Ideal (𝓞 K) →* ℂ)
    (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    IsIdealPrimeIdealExistsPred K F (AnalyticZeroFree.primeInjIdealDef K P.1) = F P.1 := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      AnalyticZeroFree.primeInjIdealDef K Q.1 = AnalyticZeroFree.primeInjIdealDef K P.1 := ⟨P, rfl⟩
  rw [IsIdealPrimeIdealExistsPred, dite_eq_left_of_eq_true (eq_true h), AnalyticZeroFree.ideal_prime_inj_eq_lem K h.choose_spec]

theorem ideal_prime_ne_lem_22 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ}
    (h : IsIdealPrimeIdealExistsPred K F p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, AnalyticZeroFree.primeInjIdealDef K P.1 = p := by
  by_contra hn
  exact h (by rw [IsIdealPrimeIdealExistsPred, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def idealDef_166 (F : Ideal (𝓞 K) →* ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ IsIdealPrimeIdealExistsPred K F p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem zeta_lseries_eq_of_ideal_prime_lem_4 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ} (hp : p.Prime) :
    idealDef_166 K F p = IsIdealPrimeIdealExistsPred K F p := by
  simp [idealDef_166, hp.ne_zero, hp.factorization]

theorem zeta_lseries_eq_of_ideal_lem_6 (F : Ideal (𝓞 K) →* ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    idealDef_166 K F (AnalyticZeroFree.idealIdealDef_6 K I) = F I := by
  conv_rhs =>
    rw [← associated_iff_eq.mp (prod_normalizedFactors (AnalyticZeroFree.ideal_ne_zero_lem_4 K hI))]
  rw [AnalyticZeroFree.idealIdealDef_6, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [zeta_lseries_eq_of_ideal_prime_lem_4 K F (AnalyticZeroFree.ideal_prime_eq_lem_40 K P),
    zeta_lseries_eq_of_ideal_prime_lem_6 K F ⟨P, Ideal.isPrime_of_prime hp, h0⟩]

theorem ideal_ne_lem_14 (F : Ideal (𝓞 K) →* ℂ) (n : ℕ) (hn : idealDef_166 K F n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, AnalyticZeroFree.idealIdealDef_6 K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, AnalyticZeroFree.ideal_eq_lem_448 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := ideal_prime_ne_lem_22 K F (zeta_lseries_eq_of_ideal_prime_lem_4 K F hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (AnalyticZeroFree.zeta_lseries_eq_of_ideal_prime_lem_2 K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [AnalyticZeroFree.zeta_lseries_eq_of_ideal_lem_8 K I.2 J.2, hI, matrix_eq_zero_lem_168]

theorem zeta_lseries_eq_zero_of_ideal_lem (F : Ideal (𝓞 K) →* ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ AnalyticZeroFree.idealIdealDef_6 K I.1) :
    idealDef_166 K F n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := ideal_ne_lem_14 K F n h
  exact hn ⟨I, hI⟩

theorem norm_prop_of_ideal_lem (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Summable fun n ↦ ‖idealDef_166 K F n‖ := by
  rw [← (AnalyticZeroFree.ideal_inj_ne_lem K).summable_iff fun n hn ↦ by
    rw [zeta_lseries_eq_zero_of_ideal_lem K F n hn, norm_zero]]
  refine hF.congr fun I ↦ ?_
  simp only [Function.comp_apply, zeta_lseries_eq_of_ideal_lem_6 K F I.2]

theorem ideal_ne_of_sum_lem_6 (F : Ideal (𝓞 K) →* ℂ) :
    ∑' n, idealDef_166 K F n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← (AnalyticZeroFree.ideal_inj_ne_lem K).tsum_eq (f := fun n ↦ idealDef_166 K F n) fun n hn ↦ by
    by_contra h
    exact hn (zeta_lseries_eq_zero_of_ideal_lem K F n h)]
  exact tsum_congr fun I ↦ zeta_lseries_eq_of_ideal_lem_6 K F I.2

theorem ideal_prime_ne_lem (F : Ideal (𝓞 K) →* ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - idealDef_166 K F p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨AnalyticZeroFree.primeInjIdealDef K P.1, AnalyticZeroFree.ideal_prime_eq_lem_40 K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (AnalyticZeroFree.ideal_prime_inj_eq_lem K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - idealDef_166 K F p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [zeta_lseries_eq_of_ideal_prime_lem_4 K F (AnalyticZeroFree.ideal_prime_eq_lem_40 K P.1), zeta_lseries_eq_of_ideal_prime_lem_6]
  · have h1 : IsIdealPrimeIdealExistsPred K F p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [zeta_lseries_eq_of_ideal_prime_lem_4 K F p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := ideal_prime_ne_lem_22 K F h1
    exact ⟨P, Subtype.ext hP⟩

theorem ideal_ne_of_prime_lem (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1)) =
      ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← ideal_prime_ne_lem K F,
    EulerProduct.exp_tsum_primes_log_eq_tsum (norm_prop_of_ideal_lem K F hF), ideal_ne_of_sum_lem_6 K F]

variable {K}

noncomputable def idealDef_140 (c : ZetaLSeriesNs6 K) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := c.toFun I * (absNorm I : ℂ) ^ (-s)
  map_one' := by
    change c.toFun 1 * ((absNorm (1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) = 1
    rw [map_one, Nat.cast_one, Complex.one_cpow, mul_one, Ideal.one_eq_top, c.map_top]
  map_mul' I J := by
    change c.toFun (I * J) * ((absNorm (I * J) : ℕ) : ℂ) ^ (-s) =
      c.toFun I * (absNorm I : ℂ) ^ (-s) * (c.toFun J * (absNorm J : ℂ) ^ (-s))
    rw [c.map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem zeta_lseries_eq_of_ideal_lem_4 (c : ZetaLSeriesNs6 K) (s : ℂ) (I : Ideal (𝓞 K)) :
    idealDef_140 c s I = c.toFun I * (absNorm I : ℂ) ^ (-s) := rfl

theorem norm_le_of_ideal_lem (c : ZetaLSeriesNs6 K) (s : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ‖idealDef_140 c s I‖ ≤ (absNorm I : ℝ) ^ (-s.re) := by
  rw [zeta_lseries_eq_of_ideal_lem_4, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero fun h ↦ hI (absNorm_eq_zero_iff.mp h)),
    Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.norm_le_one I)

theorem norm_lt_of_ideal_prime_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (h0 : P ≠ ⊥) : ‖idealDef_140 c s P‖ < 1 := by
  refine (norm_le_of_ideal_lem c s h0).trans_lt ?_
  have h2 := AnalyticZeroFree.ideal_norm_ideal_le_of_fin_place_lem_14 K hP h0
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < absNorm P))
    (by linarith)

theorem ideal_norm_ne_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖idealDef_140 c s I.1‖ :=
  (AnalyticZeroFree.prime_spectrum_ideal_norm_ideal_eq_lem_10 K hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun I ↦ norm_le_of_ideal_lem c s I.2

theorem ideal_ne_of_coeff_sum_lem (c : ZetaLSeriesNs6 K) {n : ℕ} (hn : n ≠ 0) :
    c.coeff n =
      ∑' y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n}, c.toFun y.1.1 := by
  let e : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} ≃
      {I : Ideal (𝓞 K) // absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, AnalyticZeroFree.zeta_lseries_ne_of_ideal_lem K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Eq.trans ?_ (e.tsum_eq fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ c.toFun I.1).symm
  rw [tsum_eq_finsum (Set.toFinite _), ZetaLSeriesNs6.coeff]
  exact (finsum_subtype_eq_finsum_cond (f := c.toFun) fun I ↦ absNorm I = n).symm

theorem ideal_ne_of_sum_lem_2 (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    c.lseriesCoeffDef s = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealDef_140 c s I.1 := by
  have hsum := (ideal_norm_ne_lem c hs).of_norm
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
    absNorm I.1).hasSum_iff.mpr hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, ZetaLSeriesNs6.lseriesCoeffDef, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      idealDef_140 c s ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        absNorm I.1) ⟨n, y⟩).1 = c.toFun y.1.1 * (n : ℂ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, zeta_lseries_eq_of_ideal_lem_4, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_mul_right, LSeries.term_def, if_neg hn, ideal_ne_of_coeff_sum_lem c hn, Complex.cpow_neg,
    div_eq_mul_inv]

theorem ideal_prime_sum_ne_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - idealDef_140 c s P.1)) = c.lseriesCoeffDef s := by
  rw [ideal_ne_of_prime_lem K (idealDef_140 c s) (ideal_norm_ne_lem c hs), ideal_ne_of_sum_lem_2 c hs]

theorem has_sum_prop_of_norm_lem {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rfl

end ArtinDedekindLSeries.ZetaLSeriesNs20
