import Proofs.NumberField.NumberFieldPlaceMvpoly72
import Proofs.NumberField.NumberFieldFinrankRingHomLt
import Proofs.NumberField.NumberFieldFinrankExpLt

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs6836

variable {F : Type} [Field F] [NumberField F]

theorem ideal_lem_34 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) :
    FiniteMultiplicity v.asIdeal (Ideal.span {x}) :=
  FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

theorem aux_lem_136 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_61 v (x * y) = aux_sym_61 v x + aux_sym_61 v y := by
  unfold aux_sym_61
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (by rw [Ideal.span_singleton_mul_span_singleton]; exact ideal_lem_34 v (mul_ne_zero hx hy))

theorem aux_lem_108 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) : aux_sym_61 v (x ^ j) = j * aux_sym_61 v x := by
  induction j with
  | zero =>
    rw [pow_zero, zero_mul]
    unfold aux_sym_61
    exact (multiplicity_eq_zero (ideal_lem_34 v one_ne_zero)).2 (by
      rw [Ideal.dvd_span_singleton]
      exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h))
  | succ j ih => rw [pow_succ, aux_lem_136 v (pow_ne_zero _ hx) hx, ih]; ring

theorem aux_iff_lem_122 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) :
    x ∈ v.asIdeal ^ j ↔ j ≤ aux_sym_61 v x := by
  rw [← Ideal.dvd_span_singleton]
  exact (ideal_lem_34 v hx).pow_dvd_iff_le_multiplicity

theorem aux_lt_lem_868 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    ∃ N : ℕ, (N : 𝓞 F) ∈ v.asIdeal ^ j ∧ 0 < N := by
  refine ⟨Ideal.absNorm v.asIdeal ^ j, ?_, ?_⟩
  · push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) j
  · exact pow_pos (Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)) j

theorem aux_lem_29233 (hT : AuxNs4999) (hL : AuxNs2682) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ numberFieldIdealDef_3 F →
      ¬ v.asIdeal ^ (e + 1) ∣ numberFieldIdealDef_3 F → x ∈ v.asIdeal ^ e) : auxDef_11231 2 x :=
  hT _ x (hL F x fun v e h1 h2 => by
    obtain ⟨N, hN, aux_sym_6804⟩ := aux_lt_lem_868 v (e - 1)
    exact ⟨0, N, hN, aux_sym_6804, by rw [zero_pow aux_sym_6804.ne', sub_zero]; exact hx v e h1 h2⟩)

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by simp [aux_sym_2211, NumberField.house]

theorem aux_le_lem_2234 (x : 𝓞 F) (j : ℕ) : aux_sym_2211 (x ^ j) ≤ j * aux_sym_2211 x := by
  induction j with
  | zero => simp [aux_lem_30658]
  | succ j ih =>
    rw [pow_succ]
    have := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F (x ^ j) x).1
    push_cast
    linarith

theorem aux_ne_zero_lem_784 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : AuxNs311 x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ aux_sym_2211 (![a, b, a + b] j) ≤ θ ∧ aux_sym_2211 (![b, a, a] j) ≤ θ ∧
      ∀ v : HeightOneSpectrum (𝓞 F), aux_sym_61 v (![a, b, a + b] j) + aux_sym_61 v (![b, a, a] j) ≤ aux_sym_61 v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨la, lb, lc, -⟩ := hB.le
  have h_step_26621 : ∀ v, aux_sym_61 v (a * b * (a + b)) = aux_sym_61 v a + aux_sym_61 v b + aux_sym_61 v (a + b) := fun v => by
    rw [aux_lem_136 v (mul_ne_zero ha hb) hc, aux_lem_136 v ha hb]
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> refine ⟨by assumption, by assumption, by assumption, by assumption,
      fun v => by rw [h_step_26621 v]; omega⟩

theorem aux_le_lem_3795 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : AuxNs311 x θ a b) (v : HeightOneSpectrum (𝓞 F)) :
    3 * auxDef_8222 v ≤ aux_sym_61 v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  have hD : numberFieldIdealDef_3 F ≤ v.asIdeal ^ auxDef_8222 v :=
    le_trans Ideal.mul_le_left (Ideal.le_of_dvd (pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))))
  have hm : ∀ z ∈ numberFieldIdealDef_3 F, z ≠ 0 → auxDef_8222 v ≤ aux_sym_61 v z := fun z hz h_step_18726 => (aux_iff_lem_122 v h_step_18726 _).1 (hD hz)
  rw [aux_lem_136 v (mul_ne_zero ha hb) hc, aux_lem_136 v ha hb]
  have h1 := hm a hB.mem.1 ha
  have h2 := hm b hB.mem.2 hb
  have h3 := hm (a + b) (Ideal.add_mem _ hB.mem.1 hB.mem.2) hc
  omega

theorem aux_le_lem_103 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : AuxNs311 x θ a b) : 0 ≤ θ := by
  have h1 := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).1
  refine le_trans ?_ hB.le.2.2.2
  unfold numberFieldFinrankLogDef_47
  exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))])

theorem aux_lem_13818 (hT : AuxNs4999) (hL : AuxNs2682) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ numberFieldIdealDef_3 F →
      ¬ v.asIdeal ^ (e + 1) ∣ numberFieldIdealDef_3 F → ∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧
        x - z ^ N ∈ v.asIdeal ^ e) : auxDef_11231 2 x :=
  hT _ x (hL F x hx)

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by simp [aux_sym_2211, NumberField.house]

theorem aux_lt_lem_1169 {r : ℕ} (f : aux_sym_371 r) : 0 < f.e := by
  rcases f with f | f <;> simp [aux_sym_371.e]

theorem aux_le_lem_8074 (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (he : v.asIdeal ^ e ∣ numberFieldIdealDef_3 F) :
    e ≤ auxDef_8222 v + 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = δ := ⟨_, rfl⟩
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_step_12408 : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have h_step_32599 : ¬ IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  have hP0 : v.asIdeal ≠ 0 := v.ne_bot
  have hPp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have fin : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → FiniteMultiplicity v.asIdeal I := fun I hI =>
    FiniteMultiplicity.of_not_isUnit h_step_32599 hI
  obtain ⟨D', hD'⟩ := pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))
  rw [hδ] at hD'
  have h_step_2378 : ¬ v.asIdeal ∣ D' := by
    intro h
    have h1 : v.asIdeal ^ (δ + 1) ∣ differentIdeal ℤ (𝓞 F) := by
      rw [pow_succ, hD']
      exact mul_dvd_mul_left _ h
    have := ((fin _ hD0).pow_dvd_iff_le_multiplicity).1 h1
    omega
  have hle : v.asIdeal * D' ≤ (differentIdeal ℤ (𝓞 F)).radical := by
    intro z hz
    refine ⟨δ + 1, ?_⟩
    rw [hD']
    have h1 := Ideal.pow_mem_pow hz (δ + 1)
    rw [mul_pow] at h1
    exact Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) (Ideal.pow_le_self (Nat.succ_ne_zero _)) h1
  have h_step_2433 : ¬ v.asIdeal ^ 2 ∣ (differentIdeal ℤ (𝓞 F)).radical := by
    intro h
    have h2 : v.asIdeal ^ 2 ∣ v.asIdeal * D' := Ideal.dvd_iff_le.2 (le_trans hle (Ideal.le_of_dvd h))
    rw [pow_two] at h2
    exact h_step_2378 ((mul_dvd_mul_iff_left hP0).1 h2)
  have h_step_53201 : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)).radical ≤ 1 := by
    by_contra h
    exact h_step_2433 (((fin _ h_step_12408).pow_dvd_iff_le_multiplicity).2 (by omega))
  have hmul := multiplicity_mul hPp (fin _ (mul_ne_zero hD0 h_step_12408))
  have := ((fin _ (mul_ne_zero hD0 h_step_12408)).pow_dvd_iff_le_multiplicity).1 he
  unfold numberFieldIdealDef_3 at this
  unfold auxDef_8222
  omega

theorem aux_lem_6237 (v : HeightOneSpectrum (𝓞 F)) : ∃ ϖ : 𝓞 F, ϖ ≠ 0 ∧ aux_sym_61 v ϖ = 1 := by
  have aux_sym_8036 : v.asIdeal ^ 2 ≠ v.asIdeal := by
    intro h
    have h1 : v.asIdeal * v.asIdeal = v.asIdeal * 1 := by rw [mul_one, ← pow_two, h]
    have := mul_left_cancel₀ (show v.asIdeal ≠ 0 from v.ne_bot) h1
    exact v.isPrime.ne_top (by rw [this, Ideal.one_eq_top])
  obtain ⟨ϖ, hϖ, h_step_5132⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) aux_sym_8036)
  have h0 : ϖ ≠ 0 := fun h => h_step_5132 (h ▸ Submodule.zero_mem _)
  refine ⟨ϖ, h0, le_antisymm ?_ ?_⟩
  · by_contra h
    exact h_step_5132 ((aux_iff_lem_122 v h0 2).2 (by omega))
  · exact (aux_iff_lem_122 v h0 1).1 (by rwa [pow_one])

theorem aux_lem_32934 (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} (hc : c ≠ 0)
    (hz : z - c ∈ v.asIdeal ^ (aux_sym_61 v c + 1)) : z ≠ 0 ∧ aux_sym_61 v z = aux_sym_61 v c := by
  have hc1 : c ∉ v.asIdeal ^ (aux_sym_61 v c + 1) := fun h => by
    have := (aux_iff_lem_122 v hc _).1 h
    omega
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    rw [zero_sub, Ideal.neg_mem_iff] at hz
    exact hc1 hz
  refine ⟨h_step_18726, le_antisymm ?_ ?_⟩
  · by_contra h
    have := Ideal.sub_mem _ ((aux_iff_lem_122 v h_step_18726 _).2 (by omega : aux_sym_61 v c + 1 ≤ aux_sym_61 v z)) hz
    rw [sub_sub_cancel] at this
    exact hc1 this
  · refine (aux_iff_lem_122 v h_step_18726 _).1 ?_
    have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hz) ((aux_iff_lem_122 v hc _).2 le_rfl)
    rwa [sub_add_cancel] at this

theorem le_of_place_lem_124 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    aux_sym_2211 z ≤ Real.log B := by
  unfold aux_sym_2211
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB ?_)
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  rw [NumberField.canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

theorem ideal_log_le_of_finset_lem_3 {x : 𝓞 F} (hx : x ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (aux_sym_61 v x : ℝ) * aux_sym_127 v ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  have hdvd : ∏ v ∈ S, v.asIdeal ^ aux_sym_61 v x ∣ Ideal.span {x} := by
    refine Finset.prod_dvd_of_coprime ?_ fun v _ => pow_multiplicity_dvd _ _
    intro v _ w _ hvw
    exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun h => hvw (HeightOneSpectrum.ext h)))
  have aux_sym_6804 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6804) (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), 0 < Ideal.absNorm v.asIdeal := fun v =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (aux_sym_61 v x : ℝ) * aux_sym_127 v
      = Real.log (∏ v ∈ S, ((Ideal.absNorm (v.asIdeal ^ aux_sym_61 v x) : ℕ) : ℝ)) := by
        rw [Real.log_prod]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_pow, Nat.cast_pow, Real.log_pow]
          rfl
        · intro v _
          have := hpos v
          rw [map_pow, Nat.cast_pow]
          positivity
    _ ≤ _ := by
        refine Real.log_le_log ?_ (by exact_mod_cast hle)
        refine Finset.prod_pos fun v _ => ?_
        have := hpos v
        rw [map_pow, Nat.cast_pow]
        positivity

theorem ideal_log_le_lem_10 {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) ≤ finrank ℚ F * aux_sym_2211 x := by
  have h := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F x x).2
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393 aux_sym_17 at h
  rw [div_le_iff₀ hd] at h
  rw [Ideal.absNorm_span_singleton]
  calc Real.log ((Algebra.norm ℤ x).natAbs : ℝ) ≤ Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact Real.log_le_log (by
          have : (Algebra.norm ℤ x) ≠ 0 := by
            rwa [Ne, Algebra.norm_eq_zero_iff]
          positivity) (le_max_right _ _)
    _ ≤ _ := by linarith

theorem finrank_ideal_le_lem_11 :
    Real.log (Ideal.absNorm (numberFieldIdealDef_3 F)) ≤ 2 * (finrank ℚ F * numberFieldFinrankLogDef_102 F) := by
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_step_22190 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hdvd : (differentIdeal ℤ (𝓞 F)).radical ∣ differentIdeal ℤ (𝓞 F) := Ideal.dvd_iff_le.2 Ideal.le_radical
  have hR := Nat.le_of_dvd h_step_22190 (map_dvd Ideal.absNorm hdvd)
  have h_step_8789 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical := Nat.pos_of_ne_zero fun h => by
    rw [Ideal.absNorm_eq_zero_iff] at h
    exact hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have aux_sym_6653 : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hd : (finrank ℚ F : ℝ) * numberFieldFinrankLogDef_102 F = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := by
    unfold numberFieldFinrankLogDef_102
    rw [NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F), Nat.cast_natAbs, Int.cast_abs]
    field_simp
  unfold numberFieldIdealDef_3
  rw [map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), hd]
  have := Real.log_le_log (by exact_mod_cast h_step_8789) (by exact_mod_cast hR :
    ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical : ℕ)  : ℝ) ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)))
  linarith

theorem aux_lem_14203 {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), aux_sym_61 v x ≤ aux_sym_61 v z) : x ∣ z := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le]
  have hx' : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hz' : Ideal.span {z} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hx' hz', Multiset.le_iff_count]
  intro P
  by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
  · have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have aux_sym_6589 := h ⟨P, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    unfold aux_sym_61 at aux_sym_6589
    rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible hx',
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible hz', normalize_eq] at aux_sym_6589
  · rw [Multiset.count_eq_zero.2 hP]
    exact Nat.zero_le _

theorem le_of_place_lem_94 (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ aux_sym_2211 z := by
  have hwz : w (z : F) ≤ house (z : F) := by
    rw [← InfinitePlace.norm_embedding_eq w, NumberField.house, ← NumberField.canonicalEmbedding.apply_at]
    exact norm_le_pi_norm _ _
  rw [Real.posLog_def]
  refine max_le (aux_le_lem_8466 z) ?_
  beta_reduce
  unfold aux_sym_2211
  rcases (apply_nonneg w (z : F)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_left _ _)
  · exact Real.log_le_log h (le_trans hwz (le_max_right _ _))

theorem place_finrank_le_lem_14 {Q L : 𝓞 F} (hQ : Q ≠ 0) :
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) + Real.log (Ideal.absNorm (Ideal.span {Q})) ≤
      finrank ℚ F * (aux_sym_2211 L + aux_sym_2211 Q) := by
  have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hQ
  have hw : ∀ w : InfinitePlace F, 0 < w (Q : F) := fun w => InfinitePlace.pos_iff.2 hQF
  have aux_sym_8200 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Q : F)) =
      Real.log (Ideal.absNorm (Ideal.span {Q})) := by
    have h1 := InfinitePlace.prod_eq_abs_norm (Q : F)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    have h2 : ((Algebra.norm ℤ Q : ℤ) : ℝ) = ((Algebra.norm ℚ (Q : F) : ℚ) : ℝ) := by
      rw [← Algebra.coe_norm_int, Rat.cast_intCast]
    rw [h2, ← Rat.cast_abs, ← h1, Real.log_prod]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Real.log_pow]
    · intro w _
      exact pow_ne_zero _ (hw w).ne'
  have h_step_12338 : ∀ w : InfinitePlace F, Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F)) ≤
      Real.posLog (w (L : F)) + Real.posLog (w (Q : F)) := fun w => by
    rw [map_div₀, div_eq_mul_inv]
    have h1 := Real.posLog_mul (x := w (L : F)) (y := (w (Q : F))⁻¹)
    have h2 := Real.posLog_sub_posLog_inv (x := w (Q : F))
    linarith
  calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((L : F) / Q)) +
        Real.log (Ideal.absNorm (Ideal.span {Q}))
      = ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F))) := by
        rw [← aux_sym_8200, ← Finset.sum_add_distrib]
        simp only [mul_add]
    _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (aux_sym_2211 L + aux_sym_2211 Q) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := h_step_12338 w
        have := le_of_place_lem_94 w L
        have := le_of_place_lem_94 w Q
        linarith
    _ = finrank ℚ F * (aux_sym_2211 L + aux_sym_2211 Q) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem ideal_mem_lem_27 (v : HeightOneSpectrum (𝓞 F)) (t : 𝓞 F) (j : ℕ) :
    t ^ (Ideal.absNorm v.asIdeal ^ j) - t ∈ v.asIdeal := by
  haveI := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  have aux_sym_8036 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by
    rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply])
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard, FiniteField.pow_card_pow, sub_self]

theorem aux_sym_285 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : aux_sym_61 v (-z) = aux_sym_61 v z := by
  unfold aux_sym_61
  rw [Ideal.span_singleton_neg]

theorem aux_lem_477 (v : HeightOneSpectrum (𝓞 F)) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : aux_sym_61 v l = aux_sym_61 v l') : ∃ t : 𝓞 F, l - t * l' ∈ v.asIdeal ^ (aux_sym_61 v l' + 1) := by
  have aux_sym_5952 : Ideal.span {l'} ⊔ v.asIdeal ^ (aux_sym_61 v l' + 1) ∣ v.asIdeal ^ (aux_sym_61 v l' + 1) :=
    Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, h_step_55061⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime) _).1 aux_sym_5952
  rw [associated_iff_eq] at h_step_55061
  have hiu : i ≤ aux_sym_61 v l' := by
    by_contra hc
    have hi' : i = aux_sym_61 v l' + 1 := by omega
    have h1 : Ideal.span {l'} ≤ v.asIdeal ^ (aux_sym_61 v l' + 1) := by
      rw [← hi', ← h_step_55061]
      exact le_sup_left
    have := (aux_iff_lem_122 v hl' _).1 (h1 (Ideal.mem_span_singleton_self l'))
    omega
  have h_step_38112 : l ∈ Ideal.span {l'} ⊔ v.asIdeal ^ (aux_sym_61 v l' + 1) := by
    rw [h_step_55061]
    exact Ideal.pow_le_pow_right hiu ((aux_iff_lem_122 v hl _).2 (by omega))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h_step_38112
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨t, by rw [← hyz, add_sub_cancel_left]; exact hz⟩

theorem aux_ne_zero_lem_295 (v : HeightOneSpectrum (𝓞 F)) (δ : ℕ) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : aux_sym_61 v l = aux_sym_61 v l') : ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ δ ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (δ + 1)) ∧ l - c * l' ≠ 0 ∧ aux_sym_61 v l' + 1 ≤ aux_sym_61 v (l - c * l') ∧
      aux_sym_61 v (l - c * l') ≤ aux_sym_61 v l' + δ + 1 := by
  obtain ⟨t, ht⟩ := aux_lem_477 v hl hl' h
  have hq : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hN : ((Ideal.absNorm v.asIdeal ^ δ : ℕ) : 𝓞 F) ∈ v.asIdeal ^ δ := by
    push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) δ
  have aux_sym_6804 : 0 < Ideal.absNorm v.asIdeal ^ δ := pow_pos hq δ
  have hs : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (aux_sym_61 v l' + 1) := by
    have h1 : (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' ∈ v.asIdeal ^ (aux_sym_61 v l' + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (ideal_mem_lem_27 v t δ) ((aux_iff_lem_122 v hl' _).2 le_rfl)
    have := Ideal.sub_mem _ ht h1
    rw [show l - t * l' - (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' =
      l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring] at this
    exact this
  obtain ⟨ϖ, h_step_47700, hϖ⟩ := aux_lem_6237 v
  by_cases hc : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (aux_sym_61 v l' + δ + 2)
  · refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1), ⟨t, _, hN, aux_sym_6804, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]
      exact (aux_iff_lem_122 v (pow_ne_zero _ h_step_47700) _).2 (by rw [aux_lem_108 v h_step_47700, hϖ, mul_one])
    · have aux_sym_6653 : -(ϖ ^ (δ + 1) * l') ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ h_step_47700) hl')
      have aux_sym_1338 : aux_sym_61 v (-(ϖ ^ (δ + 1) * l')) = aux_sym_61 v l' + δ + 1 := by
        rw [aux_sym_285, aux_lem_136 v (pow_ne_zero _ h_step_47700) hl', aux_lem_108 v h_step_47700, hϖ]
        ring
      have := aux_lem_32934 v aux_sym_6653 (z := l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l') (by
        rw [aux_sym_1338, show l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l' - -(ϖ ^ (δ + 1) * l') =
          l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring]
        exact hc)
      refine ⟨this.1, ?_, ?_⟩ <;> rw [this.2, aux_sym_1338] <;> omega
  · have aux_sym_8036 : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ≠ 0 := fun h0 => hc (h0 ▸ Submodule.zero_mem _)
    refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ), ⟨t, _, hN, aux_sym_6804, by rw [sub_self]; exact Submodule.zero_mem _⟩,
      aux_sym_8036, (aux_iff_lem_122 v aux_sym_8036 _).1 hs, ?_⟩
    by_contra h2
    exact hc ((aux_iff_lem_122 v aux_sym_8036 _).2 (by omega))

theorem log_le_lem_213 (x y : 𝓞 F) : aux_sym_2211 (x - y) ≤ Real.log 2 + max (aux_sym_2211 x) (aux_sym_2211 y) := by
  have h1 : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    push_cast
    unfold NumberField.house
    rw [map_sub]
    exact norm_sub_le _ _
  unfold aux_sym_2211
  have hX : 1 ≤ max 1 (house (x : F)) := le_max_left _ _
  have hY : 1 ≤ max 1 (house (y : F)) := le_max_left _ _
  have hx' : house (x : F) ≤ max 1 (house (x : F)) := le_max_right _ _
  have hy' : house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
  rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h | h
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have h4 := Real.log_le_log (by positivity) h
    have := le_max_right (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (x : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have := le_max_left (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith

end AuxNs6836

end aux_sym_5167.Flat.AuxNs21
