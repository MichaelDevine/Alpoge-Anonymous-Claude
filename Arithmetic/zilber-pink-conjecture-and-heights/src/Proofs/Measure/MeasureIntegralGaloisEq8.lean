import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldFinrank9

set_option autoImplicit false
noncomputable section
namespace AuxNs485
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma finrank_ideal_eq_lem_10 (R : ℕ) : Ideal.absNorm (Ideal.span {(R : 𝓞 K)}) = R ^ Module.finrank ℚ K := by
  have h : (R : 𝓞 K) = algebraMap ℤ (𝓞 K) (R : ℤ) := by simp
  rw [Ideal.absNorm_span_singleton, h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

lemma aux_le_lem_115 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

lemma aux_sym_3750 (R : ℕ) (hR : R ≠ 0) (B : Finset (HeightOneSpectrum (𝓞 K))) (hB : ∀ v ∈ B, (R : 𝓞 K) ∈ v.asIdeal) :
    2 ^ B.card ≤ R ^ Module.finrank ℚ K := by
  have hd : ∏ v ∈ B, v.asIdeal ∣ Ideal.span {(R : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ (fun v aux_sym_6589 => Ideal.dvd_span_singleton.mpr (hB v aux_sym_6589))
    intro v _ w _ hvw
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)))
  have h2 := map_dvd (Ideal.absNorm (S := 𝓞 K)) hd
  rw [map_prod, finrank_ideal_eq_lem_10] at h2
  refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hR)) h2)
  exact Finset.pow_card_le_prod B _ 2 (fun v _ => aux_le_lem_115 v)

lemma aux_lem_14775 (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    m ≠ 0 → (m : 𝓞 K) ∈ v.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  refine induction_on_primes (motive := fun m : ℕ => m ≠ 0 → (m : 𝓞 K) ∈ v.asIdeal →
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal) ?_ ?_ ?_ m
  · intro h; exact absurd rfl h
  · intro _ h
    exact absurd ((Ideal.eq_top_iff_one _).mpr (by simpa using h)) v.isPrime.ne_top
  · intro p a hp ih h0 h
    rw [Nat.cast_mul] at h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact ⟨p, hp, h⟩
    · exact ih (fun ha => h0 (by rw [ha, mul_zero])) h

lemma aux_le_lem_4 (v : HeightOneSpectrum (𝓞 K)) (h : ¬ (Ideal.absNorm v.asIdeal).Prime) :
    ∃ p : ℕ, 0 < p ∧ p ^ 2 ≤ Ideal.absNorm v.asIdeal ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  have h2 := aux_le_lem_115 v
  obtain ⟨p, hp, aux_sym_6589⟩ := aux_lem_14775 v _ (by omega) (Ideal.absNorm_mem v.asIdeal)
  have hd := map_dvd (Ideal.absNorm (S := 𝓞 K)) (Ideal.dvd_span_singleton.mpr aux_sym_6589)
  rw [finrank_ideal_eq_lem_10] at hd
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨p, hp.pos, ?_, aux_sym_6589⟩
  rw [hf] at h h2 ⊢
  refine Nat.pow_le_pow_right hp.pos ?_
  rcases f with _ | _ | f
  · simp at h2
  · exact absurd (by simpa using hp) h
  · omega

lemma log_le_lem_115 {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ AuxNs288.aux_sym_7591 x := by
  have hc : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro t ht
      have := ht.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ : ℝ => 1 / Real.log x)
    (g := fun t : ℝ => 1 / Real.log t) hx intervalIntegrable_const hc.intervalIntegrable (fun t ht =>
      one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at h
  exact h

lemma card_le_lem_33 {G : Type} [Group G] [Finite G] (σ : G) : 1 ≤ AuxNs288.cardDef_108 σ * Nat.card G := by
  have h0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  unfold AuxNs288.cardDef_108
  rw [div_mul_cancel₀ _ h0.ne']
  have : 0 < {τ | IsConj σ τ}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ, IsConj.refl σ⟩
  exact_mod_cast this

lemma aux_le_lem_100 (S : Set (HeightOneSpectrum (𝓞 K))) (r : ℕ) (hr : 0 < r) (z : ℝ) (hz : 1 ≤ z)
    (h : ∀ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ≤ z ^ 2 → (Ideal.absNorm v.asIdeal).Prime → Ideal.absNorm v.asIdeal ∣ r) :
    (AuxNs288.numberFieldIdealDef S (z ^ 2) : ℝ) ≤ 2 * (Module.finrank ℚ K * (Real.log r + z * Real.log z)) := by
  have hlr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_step_26775 : 0 ≤ Real.log z := Real.log_nonneg hz
  have h_step_18726 : 0 ≤ z := by linarith
  unfold AuxNs288.numberFieldIdealDef
  by_cases hf : {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ z ^ 2}.Finite
  swap
  · rw [Set.Infinite.ncard hf]
    push_cast
    positivity
  rw [Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ⌊z⌋₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by rw [hy]; exact Nat.le_floor (by simpa using hz)
  have hyz : (y : ℝ) ≤ z := by rw [hy]; exact Nat.floor_le h_step_18726
  have hF := aux_sym_3750 (K := K) (r * y.factorial) (mul_ne_zero hr.ne' y.factorial_ne_zero) hf.toFinset (by
    intro v aux_sym_6589
    obtain ⟨hS, hN⟩ := hf.mem_toFinset.mp aux_sym_6589
    rw [Nat.cast_mul]
    by_cases hp : (Ideal.absNorm v.asIdeal).Prime
    · obtain ⟨t, ht⟩ := h v hS hN hp
      refine Ideal.mul_mem_right _ _ ?_
      rw [ht, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    · obtain ⟨p, hp0, hp2, h_step_40064⟩ := aux_le_lem_4 v hp
      have h1 : (p : ℝ) ^ 2 ≤ z ^ 2 := le_trans (by exact_mod_cast hp2) hN
      have h2 : (p : ℝ) ≤ z := (pow_le_pow_iff_left₀ (Nat.cast_nonneg p) h_step_18726 two_ne_zero).mp h1
      have h3 : p ≤ y := by rw [hy]; exact Nat.le_floor h2
      obtain ⟨t, ht⟩ := Nat.dvd_factorial hp0 h3
      refine Ideal.mul_mem_left _ _ ?_
      rw [ht, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ h_step_40064)
  have hG : 2 ^ hf.toFinset.card ≤ (r * y ^ y) ^ Module.finrank ℚ K :=
    hF.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r (Nat.factorial_le_pow y)) _)
  have hR : (2 : ℝ) ^ hf.toFinset.card ≤ ((r : ℝ) * (y : ℝ) ^ y) ^ Module.finrank ℚ K := by exact_mod_cast hG
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy1
  have hL := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow, Real.log_mul hr'.ne' (by positivity), Real.log_pow] at hL
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : (y : ℝ) * Real.log y ≤ z * Real.log z :=
    mul_le_mul hyz (Real.log_le_log hy' hyz) (Real.log_natCast_nonneg y) h_step_18726
  have h4 : (Module.finrank ℚ K : ℝ) * (Real.log r + y * Real.log y) ≤ Module.finrank ℚ K * (Real.log r + z * Real.log z) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h5 : (hf.toFinset.card : ℝ) * (1 / 2) ≤ hf.toFinset.card * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

lemma aux_sym_373 {T n d a l : ℝ} (hT : 3 ≤ T) (aux_sym_1930 : 0 ≤ n) (hn : n ≤ T) (hd : d ≤ T) (ha0 : 0 ≤ a) (ha : a ≤ T) (h_step_17229 : 0 < l)
    (hl : l ≤ T) : 2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l)) < ((T ^ 12) ^ 2 - 2) / (24 * l) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  rw [lt_div_iff₀ (by positivity)]
  have h1 : 2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l)) ≤
      2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T)) := by gcongr
  have h2 : (2 * (n * (a + T ^ 12 * (12 * l))) + 2 * T ^ 12 * (d + n * (24 * l))) * (24 * l) ≤
      (2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T))) * (24 * T) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  refine h2.trans_lt ?_
  have aux_sym_7858 : T ^ 3 ≤ T ^ 15 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_8709 : T ^ 14 ≤ T ^ 15 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have e0 : 1 ≤ T ^ 15 := one_le_pow₀ aux_sym_9572
  have aux_sym_1340 : (3 : ℝ) ^ 9 ≤ T ^ 9 := pow_le_pow_left₀ (by norm_num) hT 9
  have h_step_26119 : (3 : ℝ) ^ 9 * T ^ 15 ≤ T ^ 9 * T ^ 15 := mul_le_mul_of_nonneg_right aux_sym_1340 (by positivity)
  have aux_sym_10896 : (2 * (T * (T + T ^ 12 * (12 * T))) + 2 * T ^ 12 * (T + T * (24 * T))) * (24 * T) =
      48 * T ^ 3 + 48 * T ^ 14 + 1728 * T ^ 15 := by ring
  have aux_sym_8738 : (T ^ 12) ^ 2 = T ^ 9 * T ^ 15 := by ring
  rw [aux_sym_10896, aux_sym_8738]
  norm_num at h_step_26119
  linarith

theorem aux_lem_14386 (H : AuxNs288.AuxNs5096 2) : AuxNs3007.aux_sym_8136 := by
  intro K L _ _ _ _ _ _ σ r hr
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2 := ⟨_, rfl⟩
  rw [← hT]
  have hn : (1 : ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have ha : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have aux_sym_9278 : 3 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have hz : T ≤ T ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : (2 : ℝ) ≤ (T ^ 12) ^ 2 := by nlinarith
  have h_step_17229 : 0 < Real.log T := Real.log_pos (by linarith)
  have hl : Real.log T ≤ T := by have := Real.log_le_sub_one_of_pos aux_sym_4786; linarith
  by_contra hno
  have hc := aux_le_lem_100 (AuxNs288.galoisNumberFieldIdealDef σ) r hr (T ^ 12) (by linarith) (by
    rintro v ⟨Q, hQ, hu, -, hF⟩ hN hp
    by_contra hpr
    refine hno ⟨_, Q, hp, hpr, hQ, by rw [hu], hF, ?_⟩
    rw [← pow_mul] at hN
    exact hN)
  have hC := (abs_le.mp (H K L σ _ hx)).1
  have h_step_26368 := log_le_lem_115 hx
  have aux_sym_5417 : Real.log ((T ^ 12) ^ 2) = 24 * Real.log T := by
    rw [← pow_mul, Real.log_pow]; norm_num
  have h_step_22923 : Real.log (T ^ 12) = 12 * Real.log T := by
    rw [Real.log_pow]; norm_num
  rw [Real.sqrt_sq (by positivity), aux_sym_5417] at hC
  rw [aux_sym_5417] at h_step_26368
  rw [h_step_22923] at hc
  unfold AuxNs288.numberFieldLogDef_3 at hC
  have hN := aux_sym_373 (n := Module.finrank ℚ L) (d := Real.log |(discr L : ℝ)|) (a := Real.log r) aux_sym_9278 (by linarith) (by linarith)
    (by linarith) ha (by linarith) h_step_17229 hl
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hδ := card_le_lem_33 σ
  rw [IsGalois.card_aut_eq_finrank] at hδ
  have hmul : (Module.finrank ℚ K : ℝ) * Module.finrank K L = Module.finrank ℚ L := by
    exact_mod_cast Module.finrank_mul_finrank ℚ K L
  have hg : (0 : ℝ) ≤ Module.finrank K L := Nat.cast_nonneg _
  generalize AuxNs288.cardDef_108 σ = δ at hC hδ
  generalize (AuxNs288.numberFieldIdealDef (AuxNs288.galoisNumberFieldIdealDef σ) ((T ^ 12) ^ 2) : ℝ) = c at hC hc
  generalize AuxNs288.aux_sym_7591 ((T ^ 12) ^ 2) = I at hC h_step_26368
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * T ^ 12 * (Real.log |(discr L : ℝ)| + Module.finrank ℚ L * (24 * Real.log T)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.log r + T ^ 12 * (12 * Real.log T) := ⟨_, rfl⟩
  have h_step_30850 : 0 ≤ W := by rw [hW]; positivity
  rw [← hE, ← hW] at hN
  rw [← hW] at hc
  have h1 : δ * (I - E) ≤ c := by rw [hE]; linarith
  have h2 : 2 * (Module.finrank ℚ L * W) < I - E := by linarith
  have h3 : 0 ≤ I - E := le_trans (by positivity) h2.le
  have h4 : 1 * (I - E) ≤ δ * Module.finrank K L * (I - E) := mul_le_mul_of_nonneg_right hδ h3
  have h5 : δ * (I - E) * Module.finrank K L ≤ 2 * (Module.finrank ℚ K * W) * Module.finrank K L :=
    mul_le_mul_of_nonneg_right (h1.trans hc) hg
  rw [← hmul] at h2
  nlinarith

end AuxNs485
