module
public import Proofs.AbelianHeights.CorollariesAbelianHeights64
public import Proofs.AbelianHeights.CorollariesAbelianHeights346
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart13
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticExistsPart2

@[expose] public section

namespace Corollaries

private theorem abelian_heights_eq_lem_3158 (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : IsAbelianHeightsExistsPred136 L L' s) (hs'' : IsAbelianHeightsExistsPred136 M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [sum_mem_lem_284 hs'', sum_mem_lem_284 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [sum_mem_lem_354 hs'', sum_mem_lem_354 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem abelian_heights_ne_zero_lem_386 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) : AbelianHeightsStruct230 := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ h_ne_zero_hyp_408 ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have h_ne_zero_hyp_1102 : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have h_ne_zero_hyp_1950 : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 h_ne_zero_hyp_408
  obtain ⟨M₁, hM₁⟩ := hU _ h_ne_zero_hyp_1102
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ h_ne_zero_hyp_1950
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', h_iff_hyp_22, h_step_hyp_17830, h_step_hyp_32430, -⟩ := deriv_iff_lem_18 L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (h_iff_hyp_22 ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := core_arithmetic_prop_lem_1794 hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := abelian_heights_eq_lem_2564 hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have h_exists_hyp_336 : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨h_step_hyp_28088, h_step_hyp_19140⟩ := abelian_heights_eq_lem_3158 (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, h_step_hyp_32838, h_step_hyp_45662, h_step_hyp_62186, -⟩ := deriv_iff_lem_18 L'' (inv_ne_zero h_exists_hyp_336)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [h_step_hyp_45662, h_step_hyp_28088, h_step_hyp_17830, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_step_hyp_62186, h_step_hyp_19140, h_step_hyp_32430, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_step_hyp_32838, ← mul_assoc, inv_mul_cancel₀ h_exists_hyp_336, one_mul]
    exact hs''.1 hω

end Corollaries
