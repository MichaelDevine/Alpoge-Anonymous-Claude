module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68

@[expose] public section

noncomputable section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

namespace AbelianHeightsNs530

variable {F : Type} [Field F] [NumberField F]

lemma val_iff_of_prime_spectrum_lem_2 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    valPrimeSpectrumDef_6 v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold valPrimeSpectrumDef_6 at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [valPrimeSpectrumDef_6, h]

lemma val_iff_lem_412 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ valPrimeSpectrumDef_6 v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold valPrimeSpectrumDef_6
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma abelian_heights_eq_lem_828 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold valPrimeSpectrumDef_6
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma witt_subspace_eq_of_prime_spectrum_lem_2 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x / y) = valPrimeSpectrumDef_6 v x - valPrimeSpectrumDef_6 v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold valPrimeSpectrumDef_6
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma val_iff_lem_470 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    valPrimeSpectrumDef_6 v (x ^ n) = n * valPrimeSpectrumDef_6 v x := by
  unfold valPrimeSpectrumDef_6
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma val_le_lem_128 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma abelian_heights_le_lem_142 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ valPrimeSpectrumDef_6 v (n : F) :=
  (val_iff_lem_412 (by exact_mod_cast hn)).2 (val_le_lem_128 v n)

lemma val_eq_of_prime_spectrum_lem_2 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have h_step_hyp_16442 : valPrimeSpectrumDef_6 v ((6 * p : ℕ) : F) = 0 :=
    (val_iff_of_prime_spectrum_lem_2 (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have h_eq_hyp_1290 : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have h_eq_hyp_9028 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ valPrimeSpectrumDef_6 v (2 : F) := by simpa using abelian_heights_le_lem_142 (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ valPrimeSpectrumDef_6 v (3 : F) := by simpa using abelian_heights_le_lem_142 (F := F) v (n := 3) (by norm_num)
  have hpn := abelian_heights_le_lem_142 (F := F) v hp
  have polynomial_rings_not_lem_24 : (2 : F) ≠ 0 := by norm_num
  have convexMeasureDef_106 : (3 : F) ≠ 0 := by norm_num
  have polynomial_rings_exists_of_coeff_lem_6 : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [h_eq_hyp_1290, abelian_heights_eq_lem_828 (mul_ne_zero polynomial_rings_not_lem_24 convexMeasureDef_106) polynomial_rings_exists_of_coeff_lem_6, abelian_heights_eq_lem_828 polynomial_rings_not_lem_24 convexMeasureDef_106] at h_step_hyp_16442
  refine (val_iff_of_prime_spectrum_lem_2 (by norm_num)).1 ?_
  rw [h_eq_hyp_9028, abelian_heights_eq_lem_828 (pow_ne_zero _ polynomial_rings_not_lem_24) (pow_ne_zero _ convexMeasureDef_106), val_iff_lem_470, val_iff_lem_470]
  omega

lemma abelian_heights_le_lem_798 {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (primeSpectrumDef_68 k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold primeSpectrumDef_68
  split_ifs with h1 h2 h3
  · have : (b : ℝ) = 1 := by exact_mod_cast h1
    push_cast; linarith
  · have : (a : ℝ) = 1 := by exact_mod_cast h2.2
    push_cast; linarith
  · have : (a : ℝ) = 2 := by exact_mod_cast h3.2
    push_cast; linarith
  · have : 3 ≤ a ∨ 2 ≤ b := by omega
    rcases this with h | h
    · have : (3 : ℝ) ≤ a := by exact_mod_cast h
      push_cast; linarith
    · have : (2 : ℝ) ≤ b := by exact_mod_cast h
      push_cast; linarith

lemma val_ne_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ valPrimeSpectrumDef_6 v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (valPrimeSpectrumDef_6 v j) : ℤ) : ℝ) / 3 + ((max 0 (valPrimeSpectrumDef_6 v (j - 1728)) : ℤ) : ℝ) / 2 +
          (primeSpectrumDef_10 m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have IsConvexMeasureExistsPred82 : (0 : ℝ) ≤ ((max 0 (valPrimeSpectrumDef_6 v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (valPrimeSpectrumDef_6 v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (primeSpectrumDef_10 m k j v : ℝ) := by positivity
  by_cases core_arithmetic_eq_lem_23628 : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left core_arithmetic_eq_lem_23628]; linarith
  by_cases h_step_hyp_59630 : 1 < v.valuation F j
  · rw [ite_eq_left h_step_hyp_59630]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 h_step_hyp_59630
  have h1728 := hm core_arithmetic_eq_lem_23628
  have ha : 0 ≤ valPrimeSpectrumDef_6 v j := (val_iff_lem_412 hj).2 hint
  have hb : 0 ≤ valPrimeSpectrumDef_6 v (j - 1728) := by
    refine (val_iff_lem_412 hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h1728]
    exact max_le hint le_rfl
  have h_eq_hyp_1620 : primeSpectrumDef_10 m k j v = primeSpectrumDef_68 k (valPrimeSpectrumDef_6 v j) (valPrimeSpectrumDef_6 v (j - 1728)) := by
    unfold primeSpectrumDef_10
    rw [ite_eq_left (⟨core_arithmetic_eq_lem_23628, ha⟩ : _ ∧ _)]
  rw [h_eq_hyp_1620, max_eq_right ha, max_eq_right hb]
  by_cases hab : valPrimeSpectrumDef_6 v j = 0 ∧ valPrimeSpectrumDef_6 v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h1728, div_one]
      exact (val_iff_of_prime_spectrum_lem_2 hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h1728, div_one]
      exact (val_iff_of_prime_spectrum_lem_2 hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ valPrimeSpectrumDef_6 v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ valPrimeSpectrumDef_6 v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (primeSpectrumDef_68 k (valPrimeSpectrumDef_6 v j) (valPrimeSpectrumDef_6 v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : valPrimeSpectrumDef_6 v j ≠ 0 ∨ valPrimeSpectrumDef_6 v (j - 1728) ≠ 0 := by tauto
    have := abelian_heights_le_lem_798 ha hb hab' (hk core_arithmetic_eq_lem_23628 ha)
    linarith


lemma ideal_norm_ideal_ne_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ valPrimeSpectrumDef_6 v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (valPrimeSpectrumDef_6 v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (valPrimeSpectrumDef_6 v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (primeSpectrumDef_10 m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (val_ne_of_prime_spectrum_lem v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma prime_spectrum_prime_eq_lem : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have val_fld_1804 : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ h_step_hyp_42156 using val_fld_1804
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [h_step_hyp_42156 q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have h_mem_hyp_2074 : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← h_step_hyp_42156 q, ← h_step_hyp_42156 r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h_mem_hyp_2074
  exact Subtype.ext (by simpa using h_mem_hyp_2074)

lemma ideal_norm_ideal_lt_of_fin_place_lem_2 (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma abelian_heights_eq_zero_of_prime_spectrum_val_lem_2 {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : logarithmicRadical x = 0 := by
  have := prime_spectrum_prime_eq_lem (F := F)
  unfold logarithmicRadical
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (ideal_norm_ideal_lt_of_fin_place_lem_2 v).ne'

lemma val_eq_of_prime_spectrum_lem_6 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma sum_mem_of_prime_spectrum_lem_4 (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v core_arithmetic_eq_lem_15176 => by
    by_contra h
    exact core_arithmetic_eq_lem_15176 (hf v (by simpa using h))

omit [NumberField F] in
lemma sum_mem_of_prime_spectrum_lem (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [sum_mem_of_prime_spectrum_lem_4 s _ fun v core_arithmetic_eq_lem_15176 => by rw [finsum_eq_if]; simp [hP v core_arithmetic_eq_lem_15176]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma val_eq_of_prime_spectrum_lem_14 {v : HeightOneSpectrum (𝓞 F)} {j : F} (h1728 : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h1728, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h1728, div_one, h2]

end AbelianHeightsNs530

open AbelianHeightsNs530 in
theorem abelian_heights_ne_zero_lem_14 : AbelianHeightsNs530 := by
  intro h_le_hyp_12056 F _ _ W p k hΔ hp hk h_step_hyp_59630 h_eq_hyp_1620
  have hp0 : p ≠ 0 := by omega
  have h_eq_hyp_7056 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h_log_le_hyp_966 : log 3 ≤ log p := Real.log_le_log (by norm_num) h_eq_hyp_7056
  have h_log_le_hyp_354 : 0 < log 3 := Real.log_pos (by norm_num)
  have h_eq_hyp_7622 : 0 ≤ ht (jInv W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv W) := by positivity
    linarith
  set j := jInv W with h_step_hyp_56164
  by_cases hj : j = 0
  · rw [abelian_heights_eq_zero_of_prime_spectrum_val_lem_2 fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [abelian_heights_eq_zero_of_prime_spectrum_val_lem_2 fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have h_eq_hyp_1426 : W.c₄ ≠ 0 := fun h => hj (by simp [h_step_hyp_56164, jInv, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ valPrimeSpectrumDef_6 v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j := by
    intro v core_arithmetic_eq_lem_23628 ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : valPrimeSpectrumDef_6 v j = 3 * valPrimeSpectrumDef_6 v W.c₄ - valPrimeSpectrumDef_6 v W.Δ := by
        rw [h_step_hyp_56164, jInv, witt_subspace_eq_of_prime_spectrum_lem_2 (pow_ne_zero _ h_eq_hyp_1426) hΔ, val_iff_lem_470]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v core_arithmetic_eq_lem_23628 ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v core_arithmetic_eq_lem_15176
    rw [hs, Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
    exact ⟨val_eq_of_prime_spectrum_lem_6 hj fun h => core_arithmetic_eq_lem_15176 (Or.inl h),
      val_eq_of_prime_spectrum_lem_6 hj' fun h => core_arithmetic_eq_lem_15176 (Or.inr (Or.inl h)),
      val_eq_of_prime_spectrum_lem_6 hc0 fun h => core_arithmetic_eq_lem_15176 (Or.inr (Or.inr h))⟩
  have PolynomialRingsNs1206 := sum_mem_of_prime_spectrum_lem s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨h1, h2, h3⟩ := hout v core_arithmetic_eq_lem_15176
      have := val_eq_of_prime_spectrum_lem_14 (val_eq_of_prime_spectrum_lem_2 hp0 h3) h1 h2
      simp [this.1, this.2]
  have IsPolynomialRingsLePred180 := sum_mem_of_prime_spectrum_lem s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v core_arithmetic_eq_lem_15176 h => h (hout v core_arithmetic_eq_lem_15176).2.2
  have EB := sum_mem_of_prime_spectrum_lem s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v core_arithmetic_eq_lem_15176 => by simp [(hout v core_arithmetic_eq_lem_15176).1]
  have h_step_hyp_31576 := sum_mem_of_prime_spectrum_lem_4 s
    (fun v => ((max 0 (valPrimeSpectrumDef_6 v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v core_arithmetic_eq_lem_15176 => by
      simp [(val_iff_of_prime_spectrum_lem_2 hj).2 (hout v core_arithmetic_eq_lem_15176).1]
  have h_eq_hyp_7302 := sum_mem_of_prime_spectrum_lem_4 s
    (fun v => ((max 0 (valPrimeSpectrumDef_6 v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v core_arithmetic_eq_lem_15176 => by
      simp [(val_iff_of_prime_spectrum_lem_2 hj').2 (hout v core_arithmetic_eq_lem_15176).2.1]
  have h_eq_hyp_2682 := sum_mem_of_prime_spectrum_lem_4 s
    (fun v => (primeSpectrumDef_10 (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨h1, h2, h3⟩ := hout v core_arithmetic_eq_lem_15176
      have ha := (val_iff_of_prime_spectrum_lem_2 hj).2 h1
      have hb := (val_iff_of_prime_spectrum_lem_2 hj').2 h2
      have : primeSpectrumDef_10 (6 * p) k j v = 0 := by
        unfold primeSpectrumDef_10
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [primeSpectrumDef_68]
      simp [this]
  obtain ⟨h_mem_hyp_1468, hsub, hM⟩ := h_le_hyp_12056 F j (6 * p) (by omega)
  obtain ⟨h_step_hyp_2230, -, -⟩ := h_le_hyp_12056 F (j - 1728) 1 le_rfl
  unfold IsPrimeSpectrumIdealNormIdealLtPred2 at h_step_hyp_59630
  rw [IsPolynomialRingsLePred180] at hM
  rw [EB] at h_step_hyp_59630
  rw [h_step_hyp_31576] at h_mem_hyp_1468
  rw [h_eq_hyp_7302] at h_step_hyp_2230
  rw [h_eq_hyp_2682] at h_eq_hyp_1620
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    ideal_norm_ideal_ne_of_prime_spectrum_lem v hj hj' (m := 6 * p) (k := k) (val_eq_of_prime_spectrum_lem_2 hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_16442 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have core_arithmetic_eq_lem_23628 : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_step_hyp_29194 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [h_step_hyp_16442] at hM
  unfold logarithmicRadical
  rw [PolynomialRingsNs1206, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have h_eq_hyp_322 := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at h_eq_hyp_322
  linarith

end Arithmetic2.Variants.MatrixLinearNs12
