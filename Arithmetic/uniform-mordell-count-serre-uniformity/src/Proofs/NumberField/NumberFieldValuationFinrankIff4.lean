module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank17

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace AuxNs6317

variable {F : Type} [Field F] [NumberField F]

lemma aux_iff_lem_118 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    aux_sym_7900 v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold aux_sym_7900 at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [aux_sym_7900, h]

lemma aux_iff_lem_1759 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ aux_sym_7900 v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold aux_sym_7900
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma aux_eq_lem_4329 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma aux_eq_lem_766 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x / y) = aux_sym_7900 v x - aux_sym_7900 v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold aux_sym_7900
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma aux_eq_lem_16337 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    aux_sym_7900 v (x ^ n) = n * aux_sym_7900 v x := by
  unfold aux_sym_7900
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma aux_sym_5099 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma aux_le_lem_1106 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ aux_sym_7900 v (n : F) :=
  (aux_iff_lem_1759 (by exact_mod_cast hn)).2 (aux_sym_5099 v n)

lemma aux_eq_lem_1044 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have h_step_14477 : aux_sym_7900 v ((6 * p : ℕ) : F) = 0 :=
    (aux_iff_lem_118 (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have h_step_7413 : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have h_step_51648 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ aux_sym_7900 v (2 : F) := by simpa using aux_le_lem_1106 (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ aux_sym_7900 v (3 : F) := by simpa using aux_le_lem_1106 (F := F) v (n := 3) (by norm_num)
  have hpn := aux_le_lem_1106 (F := F) v hp
  have aux_sym_6544 : (2 : F) ≠ 0 := by norm_num
  have aux_sym_1186 : (3 : F) ≠ 0 := by norm_num
  have aux_sym_10535 : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [h_step_7413, aux_eq_lem_4329 (mul_ne_zero aux_sym_6544 aux_sym_1186) aux_sym_10535, aux_eq_lem_4329 aux_sym_6544 aux_sym_1186] at h_step_14477
  refine (aux_iff_lem_118 (by norm_num)).1 ?_
  rw [h_step_51648, aux_eq_lem_4329 (pow_ne_zero _ aux_sym_6544) (pow_ne_zero _ aux_sym_1186), aux_eq_lem_16337, aux_eq_lem_16337]
  omega

lemma aux_le_lem_7243 {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (auxDef_14068 k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold auxDef_14068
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

lemma aux_le_lem_31 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ aux_sym_7900 v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ aux_sym_7900 v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (aux_sym_7900 v j) : ℤ) : ℝ) / 3 + ((max 0 (aux_sym_7900 v (j - 1728)) : ℤ) : ℝ) / 2 +
          (numberFieldDef_29 m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have aux_sym_5944 : (0 : ℝ) ≤ ((max 0 (aux_sym_7900 v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (aux_sym_7900 v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (numberFieldDef_29 m k j v : ℝ) := by positivity
  by_cases aux_sym_10106 : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left aux_sym_10106]; linarith
  by_cases h_step_52772 : 1 < v.valuation F j
  · rw [ite_eq_left h_step_52772]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 h_step_52772
  have h1728 := hm aux_sym_10106
  have ha : 0 ≤ aux_sym_7900 v j := (aux_iff_lem_1759 hj).2 hint
  have hb : 0 ≤ aux_sym_7900 v (j - 1728) := by
    refine (aux_iff_lem_1759 hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h1728]
    exact max_le hint le_rfl
  have h_step_9445 : numberFieldDef_29 m k j v = auxDef_14068 k (aux_sym_7900 v j) (aux_sym_7900 v (j - 1728)) := by
    unfold numberFieldDef_29
    rw [ite_eq_left (⟨aux_sym_10106, ha⟩ : _ ∧ _)]
  rw [h_step_9445, max_eq_right ha, max_eq_right hb]
  by_cases hab : aux_sym_7900 v j = 0 ∧ aux_sym_7900 v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h1728, div_one]
      exact (aux_iff_lem_118 hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h1728, div_one]
      exact (aux_iff_lem_118 hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ aux_sym_7900 v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ aux_sym_7900 v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (auxDef_14068 k (aux_sym_7900 v j) (aux_sym_7900 v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : aux_sym_7900 v j ≠ 0 ∨ aux_sym_7900 v (j - 1728) ≠ 0 := by tauto
    have := aux_le_lem_7243 ha hb hab' (hk aux_sym_10106 ha)
    linarith


lemma ideal_log_le_lem_2 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ aux_sym_7900 v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ aux_sym_7900 v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (aux_sym_7900 v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (aux_sym_7900 v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (numberFieldDef_29 m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (aux_le_lem_31 v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma aux_lem_27645 : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have aux_sym_3171 : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ h_step_37183 using aux_sym_3171
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [h_step_37183 q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have h_step_26873 : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← h_step_37183 q, ← h_step_37183 r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h_step_26873
  exact Subtype.ext (by simpa using h_step_26873)

lemma ideal_log_lt_lem_2 (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma aux_eq_zero_lem_457 {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : finrankIdealLogDef_6 x = 0 := by
  have := aux_lem_27645 (F := F)
  unfold finrankIdealLogDef_6
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (ideal_log_lt_lem_2 v).ne'

lemma aux_eq_lem_1362 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma sum_eq_of_finset_lem_36 (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v aux_sym_6589 => by
    by_contra h
    exact aux_sym_6589 (hf v (by simpa using h))

omit [NumberField F] in
lemma sum_eq_of_finset_lem_11 (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [sum_eq_of_finset_lem_36 s _ fun v aux_sym_6589 => by rw [finsum_eq_if]; simp [hP v aux_sym_6589]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma aux_eq_lem_3354 {v : HeightOneSpectrum (𝓞 F)} {j : F} (h1728 : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h1728, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h1728, div_one, h2]

end AuxNs6317

open AuxNs6317 in
theorem aux_lem_2034 : AuxNs6317 := by
  intro h_step_43303 F _ _ W p k hΔ hp hk h_step_52772 h_step_9445
  have hp0 : p ≠ 0 := by omega
  have h_step_40546 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h_step_45122 : log 3 ≤ log p := Real.log_le_log (by norm_num) h_step_40546
  have h_step_17757 : 0 < log 3 := Real.log_pos (by norm_num)
  have h_step_43670 : 0 ≤ ht (aux_sym_4971 W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (aux_sym_4971 W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (aux_sym_4971 W) := by positivity
    linarith
  set j := aux_sym_4971 W with h_step_49728
  by_cases hj : j = 0
  · rw [aux_eq_zero_lem_457 fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [aux_eq_zero_lem_457 fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have h_step_8279 : W.c₄ ≠ 0 := fun h => hj (by simp [h_step_49728, aux_sym_4971, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ aux_sym_7900 v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ aux_sym_7900 v j := by
    intro v aux_sym_10106 ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : aux_sym_7900 v j = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ := by
        rw [h_step_49728, aux_sym_4971, aux_eq_lem_766 (pow_ne_zero _ h_step_8279) hΔ, aux_eq_lem_16337]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v aux_sym_10106 ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v aux_sym_6589
    rw [hs, Set.Finite.mem_toFinset] at aux_sym_6589
    exact ⟨aux_eq_lem_1362 hj fun h => aux_sym_6589 (Or.inl h),
      aux_eq_lem_1362 hj' fun h => aux_sym_6589 (Or.inr (Or.inl h)),
      aux_eq_lem_1362 hc0 fun h => aux_sym_6589 (Or.inr (Or.inr h))⟩
  have aux_sym_5432 := sum_eq_of_finset_lem_11 s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v aux_sym_6589 => by
      obtain ⟨h1, h2, h3⟩ := hout v aux_sym_6589
      have := aux_eq_lem_3354 (aux_eq_lem_1044 hp0 h3) h1 h2
      simp [this.1, this.2]
  have aux_sym_9478 := sum_eq_of_finset_lem_11 s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v aux_sym_6589 h => h (hout v aux_sym_6589).2.2
  have EB := sum_eq_of_finset_lem_11 s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v aux_sym_6589 => by simp [(hout v aux_sym_6589).1]
  have h_step_27847 := sum_eq_of_finset_lem_36 s
    (fun v => ((max 0 (aux_sym_7900 v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v aux_sym_6589 => by
      simp [(aux_iff_lem_118 hj).2 (hout v aux_sym_6589).1]
  have h_step_41875 := sum_eq_of_finset_lem_36 s
    (fun v => ((max 0 (aux_sym_7900 v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v aux_sym_6589 => by
      simp [(aux_iff_lem_118 hj').2 (hout v aux_sym_6589).2.1]
  have h_step_15452 := sum_eq_of_finset_lem_36 s
    (fun v => (numberFieldDef_29 (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v aux_sym_6589 => by
      obtain ⟨h1, h2, h3⟩ := hout v aux_sym_6589
      have ha := (aux_iff_lem_118 hj).2 h1
      have hb := (aux_iff_lem_118 hj').2 h2
      have : numberFieldDef_29 (6 * p) k j v = 0 := by
        unfold numberFieldDef_29
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [auxDef_14068]
      simp [this]
  obtain ⟨h_step_18074, hsub, hM⟩ := h_step_43303 F j (6 * p) (by omega)
  obtain ⟨h_step_1914, -, -⟩ := h_step_43303 F (j - 1728) 1 le_rfl
  unfold finrankIdealLogDef_4 at h_step_52772
  rw [aux_sym_9478] at hM
  rw [EB] at h_step_52772
  rw [h_step_27847] at h_step_18074
  rw [h_step_41875] at h_step_1914
  rw [h_step_15452] at h_step_9445
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    ideal_log_le_lem_2 v hj hj' (m := 6 * p) (k := k) (aux_eq_lem_1044 hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_14477 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have aux_sym_10106 : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_step_25797 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [h_step_14477] at hM
  unfold finrankIdealLogDef_6
  rw [aux_sym_5432, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have h_step_2030 := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at h_step_2030
  linarith

end aux_sym_5167.AuxNs105.aux_sym_66
