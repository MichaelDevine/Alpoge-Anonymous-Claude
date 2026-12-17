module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_iff_lem_3 (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem zmod_eq_zero_lem_2 (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem aux_lem_23983 (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [padic_iff_lem_3] at hb
  obtain ⟨σ, h₁, h₂⟩ := zmod_eq_zero_lem_2 (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [padic_iff_lem_3, map_ofNat]

private noncomputable def aux_sym_4519 (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section AuxNs972

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem aux_eq_lem_11377 : (aux_sym_4519 s • W).a₁ = W.a₁ + 2 * s := by
  simp [aux_sym_4519, variableChange_def]

private theorem aux_eq_lem_7562 : (aux_sym_4519 s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [aux_sym_4519, variableChange_def]

private theorem aux_eq_lem_7820 : (aux_sym_4519 s • W).a₃ = W.a₃ := by
  simp [aux_sym_4519, variableChange_def]

private theorem aux_eq_lem_9583 : (aux_sym_4519 s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [aux_sym_4519, variableChange_def]

private theorem aux_eq_lem_16256 : (aux_sym_4519 s • W).a₆ = W.a₆ := by
  simp [aux_sym_4519, variableChange_def]

private theorem aux_eq_lem_751 : (aux_sym_4519 s • W).b₂ = W.b₂ := by
  simp [aux_sym_4519, variableChange_b₂]

private theorem aux_eq_lem_14032 : (aux_sym_4519 s • W).b₆ = W.b₆ := by
  simp [aux_sym_4519, variableChange_b₆]

private theorem aux_eq_lem_6299 : (aux_sym_4519 s • W).b₈ = W.b₈ := by
  simp [aux_sym_4519, variableChange_b₈]

private theorem aux_lem_2717 (h : HasCuspAtOriginInternal W) : HasCuspAtOriginInternal (aux_sym_4519 s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [HasCuspAtOriginInternal, aux_eq_lem_7820, aux_eq_lem_9583, aux_eq_lem_16256, aux_eq_lem_751]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end AuxNs972

private theorem of_weierstrass_lem_12 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : AuxNs631 W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : AuxNs631 W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem exists_of_weierstrass_lem_9 (W : WeierstrassCurve ℤ_[p])
    (h : HasCuspAtOriginInternal W) : ∃ s : ℤ_[p], AuxNs631 (aux_sym_4519 s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := aux_lem_23983 W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := aux_lem_2717 W s h
  refine ⟨s, ?_⟩
  simp only [AuxNs631, pow_one, aux_eq_lem_11377, aux_eq_lem_7562]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem aux_lem_9644 : weierstrassPrimeDef_33 := by
  intro p _ W κ hW hκ
  cases κ with
  | ctor_4 n => exact absurd rfl (hκ n)
  | ctor_8 | ctor_9 | ctor_3 =>
    obtain ⟨s, hs⟩ := exists_of_weierstrass_lem_9 W hW.1
    refine ⟨aux_sym_4519 s, hs, ?_⟩
    simp only [weierstrassDef_58, aux_eq_lem_16256, aux_eq_lem_14032, aux_eq_lem_6299] at hW ⊢
    exact ⟨aux_lem_2717 W s hW.1, hW.2⟩
  | ctor_5 n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact of_weierstrass_lem_12 hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact of_weierstrass_lem_12 hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | ctor | ctor_2 | ctor_10 =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact of_weierstrass_lem_12 hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end AuxNs3019
