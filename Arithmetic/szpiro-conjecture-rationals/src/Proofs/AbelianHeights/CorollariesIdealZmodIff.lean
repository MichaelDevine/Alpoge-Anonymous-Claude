module

public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem ideal_zmod_iff_lem_2 (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem zmod_eq_zero_lem_22 (a₁ a₂ : ZMod p) (h : a₁ ^ 2 + 4 * a₂ = 0) :
    ∃ s : ZMod p, a₁ + 2 * s = 0 ∧ a₂ - s * a₁ - s ^ 2 = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨a₂, ?_⟩
    decide +revert
  · have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    refine ⟨-a₁ / 2, by field_simp; ring, ?_⟩
    field_simp
    linear_combination h

private theorem combinatorics_graph_eq_lem_4516 (W : WeierstrassCurve ℤ_[p]) (hb : (p : ℤ_[p]) ∣ W.b₂) :
    ∃ s : ℤ_[p], (p : ℤ_[p]) ∣ W.a₁ + 2 * s ∧ (p : ℤ_[p]) ∣ W.a₂ - s * W.a₁ - s ^ 2 := by
  rw [ideal_zmod_iff_lem_2] at hb
  obtain ⟨σ, h₁, h₂⟩ := zmod_eq_zero_lem_22 (PadicInt.toZMod W.a₁) (PadicInt.toZMod W.a₂)
    (by simpa [b₂, map_ofNat] using hb)
  refine ⟨(σ.val : ℤ_[p]), ?_, ?_⟩ <;> simpa [ideal_zmod_iff_lem_2, map_ofNat]

private noncomputable def wittSubspaceDef_454 (s : ℤ_[p]) : VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩

section CoreArithmeticNs502

variable (W : WeierstrassCurve ℤ_[p]) (s : ℤ_[p])

private theorem abelian_heights_eq_lem_2208 : (wittSubspaceDef_454 s • W).a₁ = W.a₁ + 2 * s := by
  simp [wittSubspaceDef_454, variableChange_def]

private theorem abelian_heights_eq_lem_1510 : (wittSubspaceDef_454 s • W).a₂ = W.a₂ - s * W.a₁ - s ^ 2 := by
  simp [wittSubspaceDef_454, variableChange_def]

private theorem abelian_heights_eq_lem_1546 : (wittSubspaceDef_454 s • W).a₃ = W.a₃ := by
  simp [wittSubspaceDef_454, variableChange_def]

private theorem abelian_heights_eq_lem_1874 : (wittSubspaceDef_454 s • W).a₄ = W.a₄ - s * W.a₃ := by
  simp [wittSubspaceDef_454, variableChange_def]

private theorem abelian_heights_eq_lem_3172 : (wittSubspaceDef_454 s • W).a₆ = W.a₆ := by
  simp [wittSubspaceDef_454, variableChange_def]

private theorem abelian_heights_eq_lem_116 : (wittSubspaceDef_454 s • W).b₂ = W.b₂ := by
  simp [wittSubspaceDef_454, variableChange_b₂]

private theorem abelian_heights_eq_lem_2730 : (wittSubspaceDef_454 s • W).b₆ = W.b₆ := by
  simp [wittSubspaceDef_454, variableChange_b₆]

private theorem abelian_heights_eq_lem_1246 : (wittSubspaceDef_454 s • W).b₈ = W.b₈ := by
  simp [wittSubspaceDef_454, variableChange_b₈]

private theorem abelian_heights_eq_lem_236 (h : HasCuspAtOrigin W) : HasCuspAtOrigin (wittSubspaceDef_454 s • W) := by
  obtain ⟨h₃, h₄, h₆, hb⟩ := h
  rw [HasCuspAtOrigin, abelian_heights_eq_lem_1546, abelian_heights_eq_lem_1874, abelian_heights_eq_lem_3172, abelian_heights_eq_lem_116]
  exact ⟨h₃, dvd_sub h₄ (dvd_mul_of_dvd_right h₃ s), h₆, hb⟩

end CoreArithmeticNs502

private theorem abelian_heights_prop_lem_148 {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆) (h₁ : 1 ≤ i₁) (h₂ : 1 ≤ i₂) (h₃ : 1 ≤ i₃)
    (h₄ : 1 ≤ i₄) (h₆ : 1 ≤ i₆) : HasCoefficientOrders W 1 1 1 1 1 :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1,
    (pow_dvd_pow _ h₃).trans h.2.2.1, (pow_dvd_pow _ h₄).trans h.2.2.2.1,
    (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem abelian_heights_prop_lem_698 (W : WeierstrassCurve ℤ_[p])
    (h : HasCuspAtOrigin W) : ∃ s : ℤ_[p], HasCoefficientOrders (wittSubspaceDef_454 s • W) 1 1 1 1 1 := by
  obtain ⟨s, h₁, h₂⟩ := combinatorics_graph_eq_lem_4516 W h.2.2.2
  obtain ⟨h₃, h₄, h₆, -⟩ := abelian_heights_eq_lem_236 W s h
  refine ⟨s, ?_⟩
  simp only [HasCoefficientOrders, pow_one, abelian_heights_eq_lem_2208, abelian_heights_eq_lem_1510]
  exact ⟨h₁, h₂, h₃, h₄, h₆⟩

theorem abs_eq_lem_468 : IsPrimeExistsPred138 := by
  intro p _ W κ hW hκ
  cases κ with
  | val_fld_2236 n => exact absurd rfl (hκ n)
  | val_fld_5436 | val_fld_5670 | val_fld_2224 =>
    obtain ⟨s, hs⟩ := abelian_heights_prop_lem_698 W hW.1
    refine ⟨wittSubspaceDef_454 s, hs, ?_⟩
    simp only [IsAbsEqZeroPred26, abelian_heights_eq_lem_3172, abelian_heights_eq_lem_2730, abelian_heights_eq_lem_1246] at hW ⊢
    exact ⟨abelian_heights_eq_lem_236 W s hW.1, hW.2⟩
  | val_fld_2836 n =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    cases n with
    | zero => exact abelian_heights_prop_lem_148 hW.1 le_rfl le_rfl (by omega) (by omega) (by omega)
    | succ n =>
      exact abelian_heights_prop_lem_148 hW.1.1 le_rfl le_rfl (by omega) (by omega) (by omega)
  | val_fld_1134 | val_fld_1782 | val_fld_6626 =>
    refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [one_smul]
    exact abelian_heights_prop_lem_148 hW.1 le_rfl (by omega) (by omega) (by omega) (by omega)

end Corollaries
