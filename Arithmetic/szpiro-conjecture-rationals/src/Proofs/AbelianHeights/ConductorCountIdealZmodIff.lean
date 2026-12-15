module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem ideal_zmod_iff_lem_2 (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem abelian_heights_eq_zero_lem_38 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0) (h_ne_zero_hyp_388 : V.b₄ = 0) (h_eq_hyp_7738 : V.b₆ = 0) :
    V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [b₄, ha₃] at h_ne_zero_hyp_388
  rw [b₆, ha₃] at h_eq_hyp_7738
  have h₄ : (2 : F) * V.a₄ = 0 := by linear_combination h_ne_zero_hyp_388
  have h₆ : (2 : F) ^ 2 * V.a₆ = 0 := by linear_combination h_eq_hyp_7738
  simpa [h2] using And.intro h₄ h₆

private theorem abelian_heights_eq_zero_lem_12 {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0)
    (hb₂ : V.b₂ = 0) (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [c₄, hb₂] at hc
  rw [Δ, hb₂] at hΔ
  have h_ne_zero_hyp_388 : V.b₄ = 0 := by
    have h : (2 : F) ^ 3 * 3 * V.b₄ = 0 := by linear_combination -hc
    simpa [h2, h3] using h
  have h_eq_hyp_7738 : V.b₆ = 0 := by
    have h : (3 : F) ^ 3 * V.b₆ ^ 2 = 0 := by linear_combination -hΔ - 8 * V.b₄ ^ 2 * h_ne_zero_hyp_388
    simpa [h3] using h
  exact abelian_heights_eq_zero_lem_38 h2 ha₃ h_ne_zero_hyp_388 h_eq_hyp_7738

private def IsZmodZmodExistsPred6 (V : WeierstrassCurve (ZMod p)) : Prop :=
  ∃ C : VariableChange (ZMod p), C.u = 1 ∧
    (C • V).a₃ = 0 ∧ (C • V).a₄ = 0 ∧ (C • V).a₆ = 0 ∧ (C • V).b₂ = 0

private theorem abelian_heights_prop_of_zmod_lem_16 (V : WeierstrassCurve (ZMod 2)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : IsZmodZmodExistsPred6 V := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 12 * V.b₄ * h2
  rw [hb₂] at hΔ
  have h_eq_hyp_7738 : V.b₆ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination -hΔ - (4 * V.b₄ ^ 3 + 13 * V.b₆ ^ 2) * h2
  have ha₁ : V.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₂] at hb₂
    linear_combination hb₂ - 2 * V.a₂ * h2
  have ha₃ : V.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₆] at h_eq_hyp_7738
    linear_combination h_eq_hyp_7738 - 2 * V.a₆ * h2
  obtain ⟨t, ht⟩ : ∃ t, t = V.a₆ + V.a₄ ^ 2 + V.a₄ ^ 2 * V.a₂ + V.a₄ ^ 3 := ⟨_, rfl⟩
  have h_step_hyp_56898 : V.a₄ ^ 2 = V.a₄ := ZMod.pow_card _
  have h_has_deriv_hyp_4 : t ^ 2 = t := ZMod.pow_card _
  refine ⟨⟨1, V.a₄, 0, t⟩, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₃, variableChange_a₄, variableChange_a₆, variableChange_b₂,
      inv_one, Units.val_one, one_pow, one_mul]
  · linear_combination ha₃ + V.a₄ * ha₁ + t * h2
  · linear_combination 3 * h_step_hyp_56898 + (2 * V.a₄ + V.a₄ * V.a₂) * h2 - t * ha₁
  · linear_combination -h_has_deriv_hyp_4 - t * ha₃ - V.a₄ * t * ha₁ - ht
  · linear_combination hb₂ + 6 * V.a₄ * h2

private theorem abelian_heights_prop_of_zmod_lem_8 (V : WeierstrassCurve (ZMod 3)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : IsZmodZmodExistsPred6 V := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 8 * V.b₄ * h3
  rw [hb₂] at hΔ
  have h_ne_zero_hyp_388 : V.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.1 <| by
    linear_combination hΔ + (3 * V.b₄ ^ 3 + 9 * V.b₆ ^ 2) * h3
  have hF : V.b₆ ^ 3 = V.b₆ := ZMod.pow_card _
  set C : VariableChange (ZMod 3) := ⟨1, -V.b₆, 0, V.a₃ - V.b₆ * V.a₁⟩ with hC
  have h_eq_zero_hyp_24 : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination (V.a₃ - V.b₆ * V.a₁) * h3
  have h_eq_hyp_5992 : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hb₂ - 4 * V.b₆ * h3
  have h_not_hyp_188 : (C • V).b₄ = 0 := by
    simp only [hC, variableChange_b₄, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination h_ne_zero_hyp_388 - V.b₆ * hb₂ + 2 * V.b₆ ^ 2 * h3
  have h_step_hyp_38040 : (C • V).b₆ = 0 := by
    simp only [hC, variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hF - 2 * V.b₆ * h_ne_zero_hyp_388 + V.b₆ ^ 2 * hb₂ - V.b₆ ^ 3 * h3
  obtain ⟨h₄, h₆⟩ := abelian_heights_eq_zero_lem_38 (by decide) h_eq_zero_hyp_24 h_not_hyp_188 h_step_hyp_38040
  exact ⟨C, rfl, h_eq_zero_hyp_24, h₄, h₆, h_eq_hyp_5992⟩

private theorem abelian_heights_prop_of_zmod_lem_24 (hp : 5 ≤ p) (V : WeierstrassCurve (ZMod p))
    (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : IsZmodZmodExistsPred6 V := by
  have coeff_ne_zero_of_val_lem {n : ℕ} (h0 : 0 < n) (hn : n < 5) : (n : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).1 h)
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem (n := 2) (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem (n := 3) (by norm_num) (by norm_num)
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 ^ 2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) h3
  set C : VariableChange (ZMod p) :=
    ⟨1, -V.b₂ / 12, 0, -(V.a₃ - V.b₂ / 12 * V.a₁) / 2⟩ with hC
  have h_eq_zero_hyp_24 : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have h_eq_hyp_5992 : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have hc' : (C • V).c₄ = 0 := by rw [variableChange_c₄, hc, mul_zero]
  have h_step_hyp_55418 : (C • V).Δ = 0 := by rw [variableChange_Δ, hΔ, mul_zero]
  obtain ⟨h₄, h₆⟩ := abelian_heights_eq_zero_lem_12 h2 h3 h_eq_zero_hyp_24 h_eq_hyp_5992 hc' h_step_hyp_55418
  exact ⟨C, rfl, h_eq_zero_hyp_24, h₄, h₆, h_eq_hyp_5992⟩

private theorem abelian_heights_prop_of_zmod_lem_26 (V : WeierstrassCurve (ZMod p)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : IsZmodZmodExistsPred6 V := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact abelian_heights_prop_of_zmod_lem_16 V hc hΔ
  rcases eq_or_ne p 3 with rfl | h3
  · exact abelian_heights_prop_of_zmod_lem_8 V hc hΔ
  have := (Fact.out : p.Prime).two_le
  exact abelian_heights_prop_of_zmod_lem_24 (by omega) V hc hΔ

theorem abelian_heights_eq_lem_2498 : IsPrimeExistsPred150 := by
  intro p _ W hΔ hc
  rw [ideal_zmod_iff_lem_2] at hΔ hc
  obtain ⟨C, hu, h₃, h₄, h₆, h₂⟩ := abelian_heights_prop_of_zmod_lem_26 (W.map PadicInt.toZMod)
    (by rwa [map_c₄]) (by rwa [map_Δ])
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.r
  obtain ⟨s, hs⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.s
  obtain ⟨t, ht⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.t
  have mvpoly_poly_coeff_eq_lem_106 : ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).map PadicInt.toZMod =
      C • W.map PadicInt.toZMod := by
    rw [← map_variableChange]
    congr 1
    ext <;> simp [VariableChange.map, hu, hr, hs, ht]
  refine ⟨_, ⟨r, s, t, rfl⟩, ?_⟩
  simp only [HasCuspAtOrigin, ideal_zmod_iff_lem_2, ← map_a₃, ← map_a₄, ← map_a₆, ← map_b₂,
    mvpoly_poly_coeff_eq_lem_106]
  exact ⟨h₃, h₄, h₆, h₂⟩

end Corollaries.ConductorCount
