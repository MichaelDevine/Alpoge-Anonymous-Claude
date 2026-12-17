import Proofs.Measure.MeasureIntegrableIntegral24

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs376.ComplexDerivNs6

variable {N M : ℕ}

theorem of_complex_lem_739 {S : Set (AuxStruct22 M)} {L : ℝ} {p q : AuxStruct22 M} (hpq : AuxNs423 S L p q) {c : ℂ}
    (hc : c ≠ 0) : AuxNs423 S L p (c • q) := by
  induction hpq with
  | refl p c' hc' => rw [smul_smul]; exact AuxNs423.refl p _ (mul_ne_zero hc hc')
  | step L p X a c' hX h_step_20085 ha hc' hch _ =>
    rw [smul_smul]; exact AuxNs423.step L p X a _ hX h_step_20085 ha (mul_ne_zero hc hc') hch

theorem aux_lem_21325 {S : Set (AuxStruct22 M)} {L L' : ℝ} {p q r : AuxStruct22 M} (h₁ : AuxNs423 S L p q)
    (h₂ : AuxNs423 S L' q r) : AuxNs423 S (L + L') p r := by
  induction h₂ with
  | refl q c hc => simpa using of_complex_lem_739 h₁ hc
  | step L' q X a c hX h_step_20085 ha hc _ ih =>
    rw [← add_assoc]; exact AuxNs423.step _ p X a c hX h_step_20085 ha hc (ih h₁)

theorem norm_log_of_complex_lem_5 {S : Set (AuxStruct22 M)} (X : ℂ → AuxStruct22 M) (hX : DifferentiableOn ℂ X (ball 0 1))
    (h_step_20085 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {a c : ℂ} (ha : ‖a‖ < 1) (hc : c ≠ 0) :
    AuxNs423 S (Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (X 0) (c • X a) := by
  have h0 : AuxNs423 S 0 (X 0) (X 0) := by simpa using AuxNs423.refl (S := S) (X 0) 1 one_ne_zero
  simpa using AuxNs423.step _ (X 0) X a c hX h_step_20085 ha hc h0

theorem norm_log_of_complex_lem {n : ℕ} {C : Cone N n} {S : Set (AuxStruct22 M)}
    (h_step_54115 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S)
    {A : AuxStruct22 N → AuxStruct22 M} (hA : Differentiable ℂ A) {U : Set (AuxStruct22 N)}
    (h_step_109 : ∀ x ∈ C.aux_sym_8060 ∩ U, A x ∈ S) {χ : AuxStruct22 n → AuxStruct22 N} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ∈ ball (0 : AuxStruct22 n) R, DifferentiableAt ℂ χ t ∧ χ t ∈ C.aux_sym_8060 ∩ U)
    {t₁ t₂ : AuxStruct22 n} (h₁ : t₁ ∈ ball (0 : AuxStruct22 n) (R / 4)) (h₂ : t₂ ∈ ball (0 : AuxStruct22 n) (R / 4))
    {k c : ℂ} (hk : k ≠ 0) (hc : c ≠ 0) :
    AuxNs423 S (Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R))) (k • A (χ t₁))
      (c • A (χ t₂)) := by
  rcases eq_or_ne t₁ t₂ with rfl | aux_sym_8036
  · have h0 := AuxNs423.refl (S := S) (k • A (χ t₁)) (c / k) (div_ne_zero hc hk)
    rw [smul_smul, div_mul_cancel₀ c hk] at h0
    simpa using h0
  set aux_sym_4684 := t₂ - t₁ with h_step_12493
  have hd : 0 < ‖aux_sym_4684‖ := norm_pos_iff.2 (sub_ne_zero.2 aux_sym_8036.symm)
  set u : AuxStruct22 n := ((R / (2 * ‖aux_sym_4684‖) : ℝ) : ℂ) • aux_sym_4684 with hu
  have h_step_13830 : ‖u‖ = R / 2 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, t₁ + z • u ∈ ball (0 : AuxStruct22 n) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz h₁ ⊢
    calc ‖t₁ + z • u‖ ≤ ‖t₁‖ + ‖z‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 4 + R / 2 := add_lt_add_of_lt_of_le h₁ (by rw [h_step_13830]; nlinarith [norm_nonneg z])
      _ < R := by linarith
  set D : ℂ → AuxStruct22 M := fun z => k • A (χ (t₁ + z • u)) with h_step_7547
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun z hz =>
    (((hA _).comp z ((hχ _ (hmem z hz)).1.comp z (by fun_prop))).const_smul k).differentiableWithinAt
  have h_step_48966 : ∀ z ∈ ball (0 : ℂ) 1, D z ∈ S := fun z hz =>
    h_step_54115 _ (h_step_109 _ (hχ _ (hmem z hz)).2) k hk
  set s : ℝ := 2 * ‖aux_sym_4684‖ / R with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [mem_ball_zero_iff] at h₁ h₂
    rw [hs, div_lt_one hR]
    linarith [norm_sub_le t₂ t₁]
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hch := norm_log_of_complex_lem_5 D hD h_step_48966 (a := (s : ℂ)) (c := c / k) (by rwa [hns])
    (div_ne_zero hc hk)
  have aux_sym_10045 : (s : ℂ) • u = aux_sym_4684 := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, show s * (R / (2 * ‖aux_sym_4684‖)) = 1 by
      rw [hs]; field_simp, Complex.ofReal_one, one_smul]
  have hD0 : D 0 = k • A (χ t₁) := by simp [D]
  have h_step_47264 : (c / k) • D s = c • A (χ t₂) := by
    simp only [D]
    rw [aux_sym_10045, h_step_12493, add_sub_cancel, smul_smul, div_mul_cancel₀ c hk]
  rw [hns, hD0, h_step_47264] at hch
  exact hch

theorem complex_eventually_ne_zero_of_deriv_lem (aux_sym_7773 : complexDef_582) {n : ℕ} {C : Cone N n} {S : Set (AuxStruct22 M)}
    (h_step_54115 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {A : AuxStruct22 N → AuxStruct22 M} {d : ℕ} (hA : Differentiable ℂ A)
    (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (AuxStruct22 N)} (hU : IsOpen U)
    (h_step_109 : ∀ x ∈ C.aux_sym_8060 ∩ U, A x ∈ S) {x₀ : AuxStruct22 N} (hx₀ : x₀ ∈ C.aux_sym_8060) (h_step_17379 : x₀ ∈ U) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝[C.aux_sym_8060] x₀, ∀ c : ℂ, c ≠ 0 →
      (∃ L < η, AuxNs423 S L (A x₀) (c • A x)) ∧ ∃ L < η, AuxNs423 S L (A x) (c • A x₀) := by
  obtain ⟨V, hV⟩ := ((aux_sym_7773 N n C).2.2 x₀ hx₀).2.1
  obtain ⟨χ, h_step_48452, h_step_31635, hfr⟩ := ((aux_sym_7773 N n C).2.2 x₀ hx₀).2.2.2.1 V hV
  have h_step_30991 : χ 0 = x₀ := by simpa [complexDerivDef_41] using congrFun h_step_31635 0
  have hcov := ((aux_sym_7773 N n C).2.2 x₀ hx₀).2.2.2.2 χ 0 h_step_48452 h_step_30991 hfr
  have aux_sym_398 : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), DifferentiableAt ℂ χ t ∧ χ t ∈ C.aux_sym_8060 ∩ U := by
    filter_upwards [h_step_48452.eventually_analyticAt, hfr,
      h_step_48452.continuousAt.preimage_mem_nhds (hU.mem_nhds (h_step_30991 ▸ h_step_17379))] with t h1 h2 h3
    exact ⟨h1.differentiableAt, h2.1, h3⟩
  obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  have hfc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ ?_
    · exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    · norm_num
  obtain ⟨δ₀, hδ₀, h_step_3588⟩ := Metric.continuousAt_iff.1 hfc η hη
  set r := min (R / 4) (δ₀ * R / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hlen : ∀ t₁ t₂ : AuxStruct22 n, ‖t₂ - t₁‖ < 2 * r →
      Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R)) < η := by
    intro t₁ t₂ ht
    have hs : dist (2 * ‖t₂ - t₁‖ / R) 0 < δ₀ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hR]
      nlinarith [min_le_right (R / 4) (δ₀ * R / 4)]
    have h1 := h_step_3588 hs
    rw [Real.dist_eq] at h1
    simp only [add_zero, sub_zero, div_one, Real.log_one] at h1
    exact (le_abs_self _).trans_lt h1
  have h_step_23048 : (0 : AuxStruct22 n) ∈ ball (0 : AuxStruct22 n) r := mem_ball_self hr0
  have hsub : ball (0 : AuxStruct22 n) r ⊆ ball 0 (R / 4) := ball_subset_ball (min_le_left _ _)
  have hd : ∀ t₁ ∈ ball (0 : AuxStruct22 n) r, ∀ t₂ ∈ ball (0 : AuxStruct22 n) r, ‖t₂ - t₁‖ < 2 * r := by
    intro t₁ h₁ t₂ h₂
    rw [mem_ball_zero_iff] at h₁ h₂
    linarith [norm_sub_le t₂ t₁]
  filter_upwards [hcov (ball 0 r) (ball_mem_nhds 0 hr0), self_mem_nhdsWithin] with x hx hxC
  obtain ⟨t, ht, c', rfl⟩ := hx
  intro c hc
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact hxC.1 (zero_smul _ _)
  rw [hAs]
  refine ⟨⟨_, hlen 0 t (hd 0 h_step_23048 t ht), ?_⟩, ⟨_, hlen t 0 (hd t ht 0 h_step_23048), ?_⟩⟩
  · have h1 := norm_log_of_complex_lem h_step_54115 hA h_step_109 hR hRb (hsub h_step_23048) (hsub ht) one_ne_zero
      (mul_ne_zero hc (pow_ne_zero d hc'))
    rwa [one_smul, h_step_30991, ← smul_smul] at h1
  · have h1 := norm_log_of_complex_lem h_step_54115 hA h_step_109 hR hRb (hsub ht) (hsub h_step_23048) (pow_ne_zero d hc') hc
    rwa [h_step_30991] at h1

end aux_sym_5167.AuxNs5459.AuxNs376.ComplexDerivNs6
