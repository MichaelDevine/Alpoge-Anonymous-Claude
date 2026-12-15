module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.MatrixLinear.CorollariesMatrixLinearLt
public import Proofs.AbelianHeights.CorollariesAbelianHeights346

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_22316 {L₁ L₂ : PeriodPair}
    (IsTensorLiouvillePropPred10 : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ convexMeasureDef_76 L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ convexMeasureDef_76 L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ convexMeasureDef_76 L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := deriv_iff_lem_18 L₂ hα0
  obtain ⟨n, hn, prop_fld_1452⟩ := matrix_linear_lt_lem_300 (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have core_arithmetic_le_lem_1142 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 core_arithmetic_le_lem_1142
  have hint : ∀ β ∈ convexMeasureDef_76 L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := IsTensorLiouvillePropPred10 (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := prop_fld_1452 _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((convexMeasureDef_76 L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have h_mem_hyp_2502 : k₀ ∈ (convexMeasureDef_76 L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using h_mem_hyp_2502, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have h_mem_hyp_2930 : (n : ℤ) ∈ (convexMeasureDef_76 L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at h_mem_hyp_2930
    obtain ⟨m, hm⟩ := h_mem_hyp_2930
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have h_mem_hyp_1552 : k ∈ (convexMeasureDef_76 L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at h_mem_hyp_1552
    obtain ⟨m, rfl⟩ := h_mem_hyp_1552
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end Corollaries
