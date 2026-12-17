module
public import Proofs.Weierstrass.WeierstrassComplexFinset2
public import Proofs.Weierstrass.WeierstrassLinIndepComplex
public import Proofs.Weierstrass.WeierstrassSubmoduleRingHomEq
public import Proofs.Complex.ComplexFinset

@[expose] public section

namespace AuxNs3019

private theorem eq_of_weierstrass_ring_hom_lem_27 (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : complexFinsetDef_9 L L' s) (hs'' : complexFinsetDef_9 M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [weierstrass_sum_eq_lem hs'', weierstrass_sum_eq_lem hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [weierstrass_sum_eq_lem_2 hs'', weierstrass_sum_eq_lem_2 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem aux_lem_33084 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) : weierstrassNumberFieldRingHomDef_7 := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ h_step_12010 ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have h_step_30078 : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have h_step_52330 : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 h_step_12010
  obtain ⟨M₁, hM₁⟩ := hU _ h_step_30078
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ h_step_52330
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', h_step_7455, h_step_15737, h_step_28584, -⟩ := weierstrass_iff_of_complex_lem_2 L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (h_step_7455 ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := complex_finset_exists_lem hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := weierstrass_complex_eq_of_ring_hom_lem hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have h_step_41725 : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨h_step_24829, h_step_16927⟩ := eq_of_weierstrass_ring_hom_lem_27 (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, h_step_28947, h_step_40323, h_step_55052, -⟩ := weierstrass_iff_of_complex_lem_2 L'' (inv_ne_zero h_step_41725)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [h_step_40323, h_step_24829, h_step_15737, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_step_55052, h_step_16927, h_step_28584, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_step_28947, ← mul_assoc, inv_mul_cancel₀ h_step_41725, one_mul]
    exact hs''.1 hω

end AuxNs3019
