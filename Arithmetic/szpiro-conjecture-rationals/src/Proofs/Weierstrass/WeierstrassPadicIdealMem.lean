module

public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma ideal_mem_lem_43 (x : ℤ_[p]) :
    ∃ n : ℤ, x - n ∈ Ideal.span {(p : ℤ_[p]) ^ 6} :=
  ⟨PadicInt.appr x 6, by simpa using PadicInt.appr_spec 6 x⟩

private lemma of_ideal_lem_108 {x : ℤ_[p]} {y : ℤ} {i : ℕ} (hi : i ≤ 6)
    (h : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6}) x = Ideal.Quotient.mk _ (y : ℤ_[p]))
    (hx : (p : ℤ_[p]) ^ i ∣ x) : (p : ℤ) ^ i ∣ y := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  have hxy := (pow_dvd_pow _ hi).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  simpa using dvd_sub hx hxy

private lemma eq_of_weierstrass_lem_90 {W : WeierstrassCurve ℤ}
    {r s t : ℤ_[p]} (h : AuxNs631
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧ (p : ℤ) ∣ (C • W).a₁ ∧ (p : ℤ) ^ 2 ∣ (C • W).a₂ ∧
      (p : ℤ) ^ 3 ∣ (C • W).a₃ ∧ (p : ℤ) ^ 4 ∣ (C • W).a₄ ∧ (p : ℤ) ^ 6 ∣ (C • W).a₆ := by
  obtain ⟨r₀, hr⟩ := ideal_mem_lem_43 r
  obtain ⟨s₀, hs⟩ := ideal_mem_lem_43 s
  obtain ⟨t₀, ht⟩ := ideal_mem_lem_43 t
  have aux_sym_5060 :
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) =
      (((⟨1, r₀, s₀, t₀⟩ : VariableChange ℤ) • W).baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) := by
    simp only [baseChange, ← map_variableChange]
    congr 1
    ext
    · simp
    · exact Ideal.Quotient.eq.mpr (by simpa using hr)
    · exact Ideal.Quotient.eq.mpr (by simpa using hs)
    · exact Ideal.Quotient.eq.mpr (by simpa using ht)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ⟨⟨1, r₀, s₀, t₀⟩, rfl,
    by simpa using of_ideal_lem_108 (by norm_num) (congrArg a₁ aux_sym_5060) h₁,
    of_ideal_lem_108 (by norm_num) (congrArg a₂ aux_sym_5060) h₂,
    of_ideal_lem_108 (by norm_num) (congrArg a₃ aux_sym_5060) h₃,
    of_ideal_lem_108 (by norm_num) (congrArg a₄ aux_sym_5060) h₄,
    of_ideal_lem_108 le_rfl (congrArg a₆ aux_sym_5060) h₆⟩

private lemma weierstrass_eq_lem_3 {W : WeierstrassCurve ℤ} (h₁ : (p : ℤ) ∣ W.a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ W.a₂) (h₃ : (p : ℤ) ^ 3 ∣ W.a₃) (h₄ : (p : ℤ) ^ 4 ∣ W.a₄)
    (h₆ : (p : ℤ) ^ 6 ∣ W.a₆) :
    ∃ (W₁ : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W₁.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = (p : ℤ) ^ 12 * W₁.Δ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, h_step_48336⟩ := h₆
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨Units.mk0 (p : ℚ) hp, 0, 0, 0⟩, ?_, ?_⟩
  · ext <;> simp [variableChange_def, baseChange, hc₁, hc₂, hc₃, hc₄, h_step_48336] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, hc₁, hc₂, hc₃, hc₄, h_step_48336]
    ring

private lemma of_weierstrass_lem_15 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℤ) (hu : C.u = 1) (h₁ : (p : ℤ) ∣ (C • W).a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ (C • W).a₂) (h₃ : (p : ℤ) ^ 3 ∣ (C • W).a₃)
    (h₄ : (p : ℤ) ^ 4 ∣ (C • W).a₄) (h₆ : (p : ℤ) ^ 6 ∣ (C • W).a₆) : ¬ IsGloballyMinimalInternal W := by
  obtain ⟨W₁, C₁, hW₁, hΔ₁⟩ := weierstrass_eq_lem_3 h₁ h₂ h₃ h₄ h₆
  have h_step_28490 : (C • W).Δ = W.Δ := by simp [variableChange_Δ, hu]
  rw [h_step_28490] at hΔ₁
  intro aux_sym_2099
  have hle := aux_sym_2099 (C₁ * C.baseChange ℚ) W₁ (by
    rw [hW₁, mul_smul, VariableChange.baseChange, baseChange, baseChange, map_variableChange])
  have aux_sym_8036 : W₁.Δ ≠ 0 := by
    rintro h0
    exact hΔ (by rw [hΔ₁, h0, mul_zero])
  have hp1 : (1 : ℤ) < |(p : ℤ) ^ 12| := by
    rw [abs_of_nonneg (by positivity)]
    exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
  rw [hΔ₁, abs_mul] at hle
  exact absurd hle (not_le.2 (lt_mul_of_one_lt_left (abs_pos.2 aux_sym_8036) hp1))

theorem aux_lem_31941 : auxDef_10216 := by
  intro h_step_43166 W p _ hΔ aux_sym_2099
  have h_step_49276 : (W.baseChange ℤ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  obtain ⟨W', ⟨r, s, t, rfl⟩, ⟨κ, hκ⟩ | h_step_26621⟩ := h_step_43166 p _ h_step_49276
  · exact ⟨⟨1, r, s, t⟩, κ, rfl, hκ⟩
  · obtain ⟨C, hu, h₁, h₂, h₃, h₄, h₆⟩ := eq_of_weierstrass_lem_90 h_step_26621
    exact absurd aux_sym_2099 (of_weierstrass_lem_15 hΔ C hu h₁ h₂ h₃ h₄ h₆)

end AuxNs3019
