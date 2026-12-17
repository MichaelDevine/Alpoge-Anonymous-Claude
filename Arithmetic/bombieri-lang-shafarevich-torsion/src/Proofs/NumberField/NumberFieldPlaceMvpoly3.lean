module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

namespace NumberFieldPlaceNs8

open MvPolynomial NumberField Height Module

def aux_sym_42 (P B Z aux_sym_9593 W₁ k l δ d Δ c : ℝ) : ℝ :=
  let AuxStruct232 := aux_sym_9593 + B * W₁
  let aux_sym_4159 := l + AuxStruct232 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + aux_sym_4159) + Δ + 1) + B + 1
  (P + 1) + (AuxStruct232 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (AuxStruct232 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + aux_sym_4159) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def auxDef_14102 (P B Z aux_sym_9593 W₁ k l δ d Δ c : ℕ) : ℕ :=
  let AuxStruct232 := aux_sym_9593 + B * W₁
  let aux_sym_4159 := l + AuxStruct232 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + aux_sym_4159) + Δ + 1) + B + 1
  (P + 1) + (AuxStruct232 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (AuxStruct232 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + aux_sym_4159) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma aux_eq_lem_14027 (P B Z aux_sym_9593 W₁ k l δ d Δ c : ℕ) :
    ((auxDef_14102 P B Z aux_sym_9593 W₁ k l δ d Δ c : ℕ) : ℝ) = aux_sym_42 P B Z aux_sym_9593 W₁ k l δ d Δ c := by
  simp only [auxDef_14102, aux_sym_42]
  push_cast
  ring

lemma aux_le_lem_1485 {P B Z aux_sym_9593 W₁ k l δ d Δ c P' B' Z' h_step_4613 W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (h_step_1054 : 0 ≤ Z) (h_step_14704 : 0 ≤ aux_sym_9593) (h_step_30850 : 0 ≤ W₁) (aux_sym_6142 : 0 ≤ k)
    (h_step_17229 : 0 ≤ l) (aux_sym_6035 : 0 ≤ δ) (aux_sym_6653 : 0 ≤ d) (h_step_36501 : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (aux_sym_5944 : Z ≤ Z') (hL : aux_sym_9593 ≤ h_step_4613) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    aux_sym_42 P B Z aux_sym_9593 W₁ k l δ d Δ c ≤ aux_sym_42 P' B' Z' h_step_4613 W₁' k' l' δ' d' Δ' c' := by
  have h_step_23601 : 0 ≤ P' := hP0.trans hP
  have h_step_35633 : 0 ≤ B' := hB0.trans hB
  have h_step_17429 : 0 ≤ Z' := h_step_1054.trans aux_sym_5944
  have h_step_26248 : 0 ≤ h_step_4613 := h_step_14704.trans hL
  have h_step_2591 : 0 ≤ W₁' := h_step_30850.trans hW
  have h_step_2061 : 0 ≤ k' := aux_sym_6142.trans hk
  have h_step_51346 : 0 ≤ l' := h_step_17229.trans hl
  have h_step_31815 : 0 ≤ δ' := aux_sym_6035.trans hδ
  have h_step_20583 : 0 ≤ d' := aux_sym_6653.trans hd
  have h_step_14850 : 0 ≤ Δ' := h_step_36501.trans hΔ
  have h_step_39290 : 0 ≤ c' := hc0.trans hc
  simp only [aux_sym_42]
  gcongr

lemma aux_le_lem_8643 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma coeff_sum_le_lem_5 (𝒞 : Cone) {N : ℕ} (hs : 𝒞.AuxNs597 N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, h_step_26345, h_step_5579, h_step_16137, _, _, _, h_step_31419, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (h_step_31419 f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (aux_le_lem_8643 (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (h_step_31419 f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def mvpolyLogCardDef (𝒞 : Cone) (P B Z aux_sym_9593 aux_sym_4261 d K : ℕ) : ℝ :=
  aux_sym_42 P B Z aux_sym_9593 (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + aux_sym_4261)) (Fintype.card 𝒞.Φ)

def bound (FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 : ℕ → ℕ) (N : ℕ) : ℕ :=
  auxDef_14102 (FP N) (aux_sym_10213 N) (aux_sym_9505 N) (aux_sym_3875 N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + aux_sym_4804 N)) N

lemma aux_le_lem_4859 {FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.AuxNs597 N) (hd : d ≤ N) (hK : K ≤ N) :
    mvpolyLogCardDef 𝒞 (FP N) (aux_sym_10213 N) (aux_sym_9505 N) (aux_sym_3875 N) (aux_sym_4804 N) d K ≤ bound FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 N := by
  have h_step_12165 := coeff_sum_le_lem_5 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, h_step_5579, h_step_16137, _, h_step_11970, h_step_47642, h_step_31419, _⟩ := hs
  have h_step_40237 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => h_step_11970 j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N h_step_5579
    omega
  have aux_sym_8921 : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (h_step_31419 f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N h_step_16137)
  have aux_sym_5417 : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, aux_eq_lem_14027, mvpolyLogCardDef]
  refine aux_le_lem_1485 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast h_step_47642) aux_sym_5417
    (by exact_mod_cast aux_sym_8921) (by exact_mod_cast hd) ?_ (by exact_mod_cast h_step_16137)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma computable_lem_479 {FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable aux_sym_10213) (aux_sym_5944 : Computable aux_sym_9505) (hL : Computable aux_sym_3875) (hD : Computable aux_sym_4804) :
    Computable (bound FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804) := by
  have aux_sym_1264 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have aux_sym_5406 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 N
  simp only [bound, auxDef_14102]
  repeat' first
    | apply aux_sym_1264 | apply hmul | apply aux_sym_5406 | exact hP | exact hB | exact aux_sym_5944 | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma aux_lem_6268 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : aux_sym_10522 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.ringHomComplexNormDef_10 C t y) :
    D.ringHomComplexNormDef_10 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_step_42786, b₆, h_step_55852⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_step_55852 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, aux_sym_3246⟩ := h_step_42786 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (aux_sym_3246 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, aux_sym_3246⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (aux_sym_3246 f).trans h₁⟩

lemma aux_eq_lem_2179 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma finrank_ring_hom_ne_zero_of_number_field_lem {L' : Type} [Field L'] [NumberField L'] {ι : Type}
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

end NumberFieldPlaceNs8

end aux_sym_5167.aux_sym_6953
