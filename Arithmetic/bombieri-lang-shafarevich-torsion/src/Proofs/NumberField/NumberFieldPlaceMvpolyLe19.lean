module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module

private lemma finrank_ring_hom_le_of_number_field_lem_2 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B aux_sym_9593 : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ aux_sym_9593) (hH : B < H) {N : ℕ} (aux_sym_6804 : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (h_step_9593 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (h_step_43223 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp aux_sym_9593 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.aux_sym_4097 s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.aux_sym_4097 s₀ t y v)‖ ≤
      Real.exp (aux_sym_9593 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.aux_sym_4097 (s₀ / N) t y v = 𝒞.aux_sym_4097 s₀ t y v / (N : L') ^ 𝒞.aux_sym_257 v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.aux_sym_4097 (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.aux_sym_4097 (s₀ / N) t y v)‖ ≤ Real.exp (aux_sym_9593 + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.aux_sym_4097 (s₀ / N) t y v) ≤
      finrank ℚ L' * (aux_sym_9593 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have h_step_14151 : 0 ≤ H + B := by linarith
  have h_step_45803 : (0 : ℝ) < N := by exact_mod_cast aux_sym_6804
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have aux_sym_10764 : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := h_step_43223 (φ.comp (algebraMap L L'))
    exact norm_exp_le_of_complex_lem_36 (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.aux_sym_4097 s₀ t y v)‖ ≤ Real.exp (aux_sym_9593 + (H + B) * 𝒞.aux_sym_257 v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.aux_sym_4097, Sum.elim_inl, Cone.aux_sym_257, Nat.cast_one, mul_one]
      exact (aux_sym_10764 φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.aux_sym_4097, Sum.elim_inr, Cone.aux_sym_257, map_mul, map_pow, norm_mul,
        norm_pow]
      have h_step_25019 : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := aux_sym_10764 φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp aux_sym_9593 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp aux_sym_9593 *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp aux_sym_9593 * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (aux_sym_9593 + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have aux_sym_2075 : ∀ v, 𝒞.aux_sym_4097 (s₀ / N) t y v =
      𝒞.aux_sym_4097 s₀ t y v / (N : L') ^ 𝒞.aux_sym_257 v := by
    rintro (a | j)
    · simp only [Cone.aux_sym_4097, Sum.elim_inl, Cone.aux_sym_257, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.aux_sym_4097, Sum.elim_inr, Cone.aux_sym_257, map_div₀, map_natCast, div_pow]
      ring
  have h_step_36387 : ∀ v, Real.exp (H * 𝒞.aux_sym_257 v) ≤ (N : ℝ) ^ 𝒞.aux_sym_257 v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have h_step_21819 : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.aux_sym_4097 s₀ t y v)‖ ≤ Real.exp (aux_sym_9593 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := sum_le_lem_67 𝒞 v
    nlinarith
  have h_step_28264 : ∀ v, IsIntegral ℤ (𝒞.aux_sym_4097 s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.aux_sym_4097, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.aux_sym_4097] using h_step_9593 j
  refine ⟨h_step_28264, h_step_21819, aux_sym_2075, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := h_step_43223 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [aux_sym_2075]
    simp only [Cone.aux_sym_4097, Sum.elim_inl, Cone.aux_sym_257, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      norm_exp_le_of_complex_lem_7 (by linarith) ha
    rw [le_div_iff₀ h_step_45803]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [aux_sym_2075, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.aux_sym_4097 s₀ t y v)‖ ≤ Real.exp (aux_sym_9593 + (H + B) * 𝒞.aux_sym_257 v) := hxt φ v
      _ = Real.exp (aux_sym_9593 + B * 𝒞.aux_sym_257 v) * Real.exp (H * 𝒞.aux_sym_257 v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (aux_sym_9593 + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.aux_sym_257 v := by
          gcongr
          · exact sum_le_lem_67 𝒞 v
          · exact h_step_36387 v
  · rw [aux_sym_2075, div_eq_mul_inv]
    have h_step_33088 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp h_step_45803]
      exact hN2
    have h_step_13874 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast aux_sym_6804)
    have hW := sum_le_lem_67 𝒞 v
    have h1 := finrank_le_of_number_field_ring_hom_lem (h_step_28264 v)
      (by positivity : (0 : ℝ) ≤ aux_sym_9593 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (h_step_21819 · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.aux_sym_257 v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := finrank_le_of_number_field_lem_21 (K := L') N aux_sym_6804.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left h_step_33088 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.aux_sym_4097 s₀ t y v * ((N : L') ^ 𝒞.aux_sym_257 v)⁻¹)
        ≤ logHeight₁ (𝒞.aux_sym_4097 s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.aux_sym_257 v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma aux_eq_lem_2179 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma finrank_ring_hom_ne_zero_of_number_field_lem {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu aux_sym_3883 : ℝ} (hB' : 0 ≤ B') (h_step_47210 : B' < H')
    {N : ℕ} (aux_sym_6804 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (h_step_43223 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (h_step_21538 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (h_step_10233 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (aux_sym_3883 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ aux_sym_3883 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|aux_sym_3883| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |aux_sym_3883| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have h_step_45803 : (N : L') ≠ 0 := by exact_mod_cast aux_sym_6804.ne'
  have h_step_42370 : (0 : ℝ) < N := by exact_mod_cast aux_sym_6804
  have h_step_33088 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp h_step_42370]; exact hN2
  set G : L' := (N : L') / s' with hG
  have h_step_41509 : G ≠ 0 := div_ne_zero h_step_45803 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have aux_sym_10764 : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := h_step_43223 φ
    rw [hnorm, div_le_iff₀ h_step_42370]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := norm_exp_le_of_complex_lem_36 (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have aux_sym_8976 : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := h_step_43223 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ h_step_42370]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := norm_exp_le_of_complex_lem_7 (by linarith) h1
  obtain ⟨A, hA1, hA2, aux_sym_5044⟩ := h_step_10233 (fun f => u f / G) (B' + 1) (fun φ => by simpa using aux_sym_8976 φ)
    (fun φ f => (aux_sym_10764 φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (finrank_le_of_number_field_lem_21 N aux_sym_6804.ne').trans (mul_le_mul_of_nonneg_left h_step_33088 hn)
  have aux_sym_10045 : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine finrank_le_of_number_field_ring_hom_lem (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := h_step_43223 φ
    exact norm_exp_le_of_complex_lem_36 (h2 f)
  have h_step_14136 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (aux_sym_10045 f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, h_step_41509, ?_, fun φ => ⟨aux_sym_8976 φ, aux_sym_10764 φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : aux_sym_3883 * (B' + 1 + 1) ≤ |aux_sym_3883| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [aux_eq_lem_2179]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := h_step_43223 φ₀
    have h_step_26989 : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul h_step_26989
    have h_step_53231 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (aux_sym_10045 f) (h_step_21538 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN h_step_53231
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [aux_eq_lem_2179]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => h_step_14136 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have h_step_54353 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ aux_sym_3883 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := aux_sym_5044 f
      _ ≤ |aux_sym_3883| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_step_54353
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

theorem aux_lem_20116 : auxDef_1740 := by
  intro h_step_31349 hBS h_step_10233 h_step_8232 h_step_30293 𝒞 g d K a₀ α
  obtain ⟨CP, h_step_5293⟩ := h_step_31349 d
  obtain ⟨aux_sym_5273, hCB⟩ := hBS d 𝒞.θ
  obtain ⟨h_step_44306, h_step_533⟩ := hBS d 𝒞.Φ
  obtain ⟨aux_sym_3883, h_step_48370⟩ := h_step_10233 d g 𝒞.Φ
  obtain ⟨aux_sym_5538, aux_sym_7773⟩ := h_step_8232 𝒞
  obtain ⟨aux_sym_4261, hCD⟩ := h_step_30293 𝒞 d
  obtain ⟨P, h_step_45036⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = |aux_sym_5273| := ⟨_, rfl⟩
  obtain ⟨B', h_step_9051⟩ : ∃ B' : ℝ, B' = |h_step_44306| := ⟨_, rfl⟩
  obtain ⟨Z, h_step_28647⟩ : ∃ Z : ℝ, Z = |aux_sym_3883| := ⟨_, rfl⟩
  obtain ⟨aux_sym_9593, h_step_50275⟩ : ∃ aux_sym_9593 : ℝ, aux_sym_9593 = |aux_sym_5538| := ⟨_, rfl⟩
  obtain ⟨aux_sym_4170, h_step_29040⟩ : ∃ aux_sym_4170 : ℝ, aux_sym_4170 = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, h_step_4589⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨aux_sym_8799, h_step_41851⟩ : ∃ aux_sym_8799 : ℝ, aux_sym_8799 = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨aux_sym_1674, h_step_21410⟩ : ∃ aux_sym_1674 : ℕ, aux_sym_1674 = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨AuxStruct232, h_step_22644⟩ : ∃ AuxStruct232 : ℝ, AuxStruct232 = aux_sym_9593 + B * aux_sym_4170 := ⟨_, rfl⟩
  obtain ⟨aux_sym_4159, h_step_17444⟩ : ∃ aux_sym_4159 : ℝ, aux_sym_4159 = Real.log (aux_sym_8799 + 1) + AuxStruct232 * aux_sym_1674 := ⟨_, rfl⟩
  obtain ⟨Δ, h_step_54219⟩ : ∃ Δ : ℝ, Δ = d * (|K| + |aux_sym_4261|) := ⟨_, rfl⟩
  obtain ⟨C₁, h_step_31215⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, h_step_54653⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + aux_sym_4159) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := h_step_45036 ▸ abs_nonneg _
  have hB0 : 0 ≤ B := h_step_18648 ▸ abs_nonneg _
  have h_step_1735 : 0 ≤ B' := h_step_9051 ▸ abs_nonneg _
  have h_step_1054 : 0 ≤ Z := h_step_28647 ▸ abs_nonneg _
  have h_step_33463 : 0 ≤ aux_sym_9593 := h_step_50275 ▸ abs_nonneg _
  have aux_sym_6200 : 1 ≤ aux_sym_4170 := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [h_step_29040]; linarith
  have aux_sym_6142 : 0 ≤ k := h_step_4589 ▸ Nat.cast_nonneg _
  have h_step_40237 : 0 ≤ aux_sym_8799 :=
    h_step_41851 ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_49328 : 0 ≤ AuxStruct232 := by rw [h_step_22644]; positivity
  have h_step_45901 : 0 ≤ aux_sym_4159 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ aux_sym_8799 + 1 by linarith)
    rw [h_step_17444]; positivity
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_step_36501 : 0 ≤ Δ := by rw [h_step_54219]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [h_step_31215]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + aux_sym_4159) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) aux_sym_6142
      positivity
    rw [h_step_54653]; linarith
  obtain ⟨C, h_step_29206⟩ : ∃ C : ℝ, C = (P + 1) + (AuxStruct232 + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (AuxStruct232 + aux_sym_4170 + 2 * aux_sym_4170 * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + aux_sym_4159) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have h_step_37252 : 0 ≤ Z * (B' + 2) := by positivity
  have h_step_2853 : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have h_step_28534 : 0 ≤ 2 * aux_sym_4170 * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have aux_sym_7198 : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have h_step_54602 : P + 1 ≤ C ∧ AuxStruct232 + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ AuxStruct232 + aux_sym_4170 + 2 * aux_sym_4170 * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + aux_sym_4159 ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have h_step_12040 : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have h_step_35402 : 0 ≤ C₂ := by linarith only [hC₂, h_step_1735]
    rw [h_step_29206]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, h_step_1735, h_step_37252, h_step_2853, h_step_12040, h_step_35402, h_step_28534, aux_sym_7198, h_step_49328, h_step_45901, aux_sym_6200, aux_sym_6142]
  obtain ⟨h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_3159, h_step_30544, h_step_48981, hCA⟩ := h_step_54602
  have h_step_37782 : CP ≤ P := h_step_45036 ▸ le_abs_self CP
  have h_step_4311 : aux_sym_5273 ≤ B := h_step_18648 ▸ le_abs_self aux_sym_5273
  have h_step_28122 : h_step_44306 ≤ B' := h_step_9051 ▸ le_abs_self h_step_44306
  have h_step_8263 : aux_sym_5538 ≤ aux_sym_9593 := h_step_50275 ▸ le_abs_self aux_sym_5538
  have h_step_15164 : aux_sym_9593 + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = AuxStruct232 := by rw [h_step_22644, h_step_29040]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ t y h_step_52168
  obtain ⟨aux_sym_8921, hgen, hrel, -, aux_sym_9449, ⟨f₀, hf₀⟩, hdisc⟩ := h_step_52168
  have h_step_31324 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have h_step_34667 : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have h_step_50196 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast aux_sym_8921
  have h_step_35628 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, h_step_53689⟩ : ∃ T : ℝ, T = numberFieldFinrankDef_40 t + 1 := ⟨_, rfl⟩
  rw [← h_step_53689]
  rw [← h_step_53689] at hdisc
  have aux_sym_9572 : 1 ≤ T := by linarith only [h_step_35628, h_step_53689]
  have h_step_43670 : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [h_step_53689, numberFieldFinrankDef_40]
    field_simp
  obtain ⟨h_step_13698, hDL, h_step_44156⟩ := finrank_log_le_of_number_field_lem_27 aux_sym_8921 aux_sym_9572 h_step_43670 hdisc (hCD L L' aux_sym_8921 t y hgen hrel)
  rw [← h_step_54219] at hDL h_step_44156
  have h_step_1608 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_step_13698
  have h_step_24943 : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right h_step_1608 (by linarith only [aux_sym_9572] : (0 : ℝ) ≤ T)
    linarith only [this, h_step_43670, h_step_31324]
  have h_step_8383 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have h_step_34230 : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, h_step_41540⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have h_step_20246 : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left aux_sym_9572 (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [h_step_41540]; linarith only [this]
  have h_step_43303 : P + B + 2 ≤ H := hC₁.trans h_step_20246
  have h_step_8519 : 0 ≤ H := by linarith only [h_step_43303, hP0, hB0]
  have h_step_24450 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [h_step_31215]; linarith only [this]
  have h_step_34704 : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [h_step_31215]; linarith only [this]
  have h_step_1195 : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right h_step_37782 (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, aux_sym_9572]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_step_24450 (by linarith only [aux_sym_9572])
      _ = H := h_step_41540.symm
  have h_step_12707 : aux_sym_5273 * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, h_step_8383]
    calc aux_sym_5273 * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_step_4311 h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [h_step_24943, hDL, aux_sym_9572]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_step_34704 (by linarith only [aux_sym_9572])
      _ = H := h_step_41540.symm
  obtain ⟨N, aux_sym_6804, hN1, hN2⟩ := exp_le_lem_25 h_step_8519
  have h_step_10567 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr aux_sym_6804.ne'
  obtain ⟨θ, h_step_23200, h_step_37396, h_step_14488, h_step_17435⟩ := h_step_5293 L h_step_13698 H (h_step_1195 _ h_step_8383 hDL)
  obtain ⟨θ', h_step_45423, h_step_49811, h_step_2638, h_step_44570⟩ := h_step_5293 L' aux_sym_8921 H (h_step_1195 _ h_step_34230 h_step_44156)
  have h_step_7007 : CP < H := by linarith only [h_step_37782, h_step_43303, hB0]
  obtain ⟨h_step_28797, aux_sym_8693, h_step_21223, h_step_19908⟩ := intermediate_field_finrank_le_of_number_field_lem_2 θ h_step_23200 h_step_7007 h_step_37396 h_step_14488 h_step_17435 aux_sym_6804 hN1 hN2
  obtain ⟨h_step_22042, h_step_25742, h_step_18494, h_step_8589⟩ :=
    intermediate_field_finrank_le_of_number_field_lem_2 θ' h_step_45423 h_step_7007 h_step_49811 h_step_2638 h_step_44570 aux_sym_6804 hN1 hN2
  have htne : t ≠ 0 := fun h => aux_sym_9449 (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, h_step_43223⟩ := hCB L h_step_13698 t htne H h_step_12707
  obtain ⟨h_step_9593, hy⟩ := aux_sym_7773 L L' t y hrel
  have h_step_10417 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := h_step_43223 φ
    exact ⟨a, by linarith only [h1, h_step_4311], fun a' => (h2 a').trans (by linarith only [h_step_4311])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp aux_sym_9593 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_step_8263)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have h_step_38876 : B < H := by linarith only [h_step_43303, hP0]
  obtain ⟨h_step_15615, h_step_33579, -, hxb, hxh⟩ :=
    finrank_ring_hom_le_of_number_field_lem_2 𝒞 t y hB0 h_step_33463 h_step_38876 aux_sym_6804 hN1 hN2 hint (h_step_9593 s₀ hint) h_step_10417 hy'
  rw [h_step_15164] at hxb
  rw [← h_step_29040] at hxh
  have h_step_2910 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr aux_sym_6804.ne'
  obtain ⟨u, h_step_37092⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.aux_sym_4097 (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.aux_sym_4097 s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.aux_sym_4097 (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [alg_hom_aeval_lem_7, map_div₀, map_natCast, div_pow]
    field_simp
  have aux_sym_1520 : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.aux_sym_4097 (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp aux_sym_4159 := fun φ f => by
    have := mvpoly_norm_le_of_ring_hom_lem 𝒞 φ _ h_step_49328 (hxb φ).2 f
    rwa [← h_step_41851, ← h_step_21410, ← h_step_17444] at this
  obtain ⟨h_step_12880, h_step_53093⟩ := finrank_aeval_le_of_number_field_lem 𝒞 _ _ aux_sym_6804 h_step_8519 h_step_45901 hN2 h_step_15615 hW aux_sym_1520
  rw [← h_step_4589] at h_step_12880 h_step_53093
  have h_step_21538 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + aux_sym_4159) := by
    rw [h_step_37092]; exact h_step_12880
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ h_step_10567)
  have h_step_13150 : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [h_step_37092, alg_hom_aeval_lem_7, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have h_step_3582 : 0 ≤ k * (H + 1) + aux_sym_4159 := by positivity
  have h_step_48907 : logHeight u ≤ d * ((C₁ * k + k + aux_sym_4159) * T) := by
    have h2 : k * (H + 1) + aux_sym_4159 ≤ (C₁ * k + k + aux_sym_4159) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left aux_sym_9572 aux_sym_6142
      have a2 : aux_sym_4159 * 1 ≤ aux_sym_4159 * T := mul_le_mul_of_nonneg_left aux_sym_9572 h_step_45901
      rw [h_step_41540]; linarith only [a1, a2]
    rw [h_step_37092]
    exact h_step_53093.trans (mul_le_mul h_step_50196 h2 h_step_3582 aux_sym_6653)
  obtain ⟨H', h_step_8668⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have h_step_8203 : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left aux_sym_9572 (show 0 ≤ C₂ by linarith only [hC₂, h_step_1735])
    rw [h_step_8668]; linarith only [this]
  have aux_sym_2871 : 0 ≤ H' := by linarith only [h_step_8203, hC₂, h_step_1735]
  have h_step_49135 : h_step_44306 * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, h_step_34230]
    have aux_sym_7472 : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + aux_sym_4159) + Δ + 1) * T := by linarith only [h_step_48907, h_step_44156, aux_sym_9572]
    calc h_step_44306 * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_step_28122 h0
      _ ≤ B' * ((d * (C₁ * k + k + aux_sym_4159) + Δ + 1) * T) := mul_le_mul_of_nonneg_left aux_sym_7472 h_step_1735
      _ = (B' * (d * (C₁ * k + k + aux_sym_4159) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + aux_sym_4159) + Δ + 1) ≤ C₂ := by rw [h_step_54653]; linarith only [h_step_1735]
          exact mul_le_mul_of_nonneg_right this (by linarith only [aux_sym_9572])
      _ = H' := h_step_8668.symm
  obtain ⟨s', hs', hint', h_step_38044⟩ := h_step_533 L' aux_sym_8921 u h_step_13150 H' h_step_49135
  have h_step_2379 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := h_step_38044 φ
    exact ⟨f, by linarith only [h1, h_step_28122], fun f' => (h2 f').trans (by linarith only [h_step_28122])⟩
  have h_step_28761 : B' < H' := by linarith only [h_step_8203, hC₂]
  obtain ⟨N', h_step_38428, h_step_25149, h_step_43383⟩ := exp_le_lem_25 aux_sym_2871
  obtain ⟨G, A, hG, hsum, hω, hA, h_step_52989, h_step_17840⟩ :=
    finrank_ring_hom_ne_zero_of_number_field_lem g u hs' h_step_1735 h_step_28761 h_step_38428 h_step_25149 h_step_43383 hint' h_step_2379 h_step_21538 (h_step_48370 L' aux_sym_8921)
  rw [← h_step_28647] at hA h_step_17840
  have h_step_33294 : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have h_step_15044 : (0 : ℝ) < finrank ℚ L := by linarith only [h_step_31324]
  have h_step_8871 : (0 : ℝ) < finrank ℚ L' := by linarith only [h_step_34667]
  have h_step_46077 : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left aux_sym_9572 (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_step_3159 (by linarith only [aux_sym_9572])
    rw [h_step_41540]; linarith only [a1, a2, h_step_37782]
  subst h_step_37092
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨h_step_22042, h_step_28797, div_ne_zero hs₀ h_step_10567, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (h_step_25742 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0])) (h_step_18494 φ ψ h)
  · exact fun φ => (aux_sym_8693 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0])) (h_step_21223 φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, aux_sym_6589⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0])) ha⟩,
      fun v => (aux_sym_6589 v).trans (Real.exp_le_exp.mpr (by
          linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, aux_sym_6589⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0])) hf⟩,
      fun f => (aux_sym_6589 f).trans (Real.exp_le_exp.mpr (by
          linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_30562, h_step_24607, h_step_34905, h_step_18007, h_step_37782, h_step_49328, hB0]))
  · exact h_step_33294 h_step_46077 h_step_8871 h_step_8589
  · exact h_step_33294 h_step_46077 h_step_15044 h_step_19908
  · intro v
    rw [aux_eq_lem_2179]
    refine h_step_33294 ?_ h_step_8871 (hxh v)
    have a1 : (AuxStruct232 + aux_sym_4170) * 1 ≤ (AuxStruct232 + aux_sym_4170) * T :=
      mul_le_mul_of_nonneg_left aux_sym_9572 (by linarith only [h_step_49328, aux_sym_6200])
    have a2 : (AuxStruct232 + aux_sym_4170 + 2 * aux_sym_4170 * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_step_30544 (by linarith only [aux_sym_9572])
    rw [h_step_41540]; linarith only [a1, a2, h_step_22644]
  · refine h_step_33294 ?_ h_step_8871 h_step_52989
    have a1 : (B' + 1 + 2 * k + aux_sym_4159) * 1 ≤ (B' + 1 + 2 * k + aux_sym_4159) * T :=
      mul_le_mul_of_nonneg_left aux_sym_9572 (by linarith only [h_step_1735, aux_sym_6142, h_step_45901])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + aux_sym_4159) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_step_48981 (by linarith only [aux_sym_9572])
    rw [h_step_41540, h_step_8668]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have aux_sym_8407 : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [h_step_1735]) aux_sym_9572)
        (by positivity)
    have aux_sym_6691 : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [h_step_1735]) aux_sym_9572)
        (by positivity)
    have aux_sym_5404 : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg h_step_36501 (by linarith only [aux_sym_9572])
      exact le_mul_of_one_le_left this h_step_34667
    have aux_sym_7472 : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [h_step_8668]; linarith only [aux_sym_8407, aux_sym_6691, aux_sym_5404, h_step_44156]
    refine h_step_33294 (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ h_step_8871 ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [aux_sym_9572])
    · calc _ ≤ _ := h_step_17840 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left aux_sym_7472 h_step_1054
        _ = _ := by ring

end aux_sym_5167.aux_sym_6953
