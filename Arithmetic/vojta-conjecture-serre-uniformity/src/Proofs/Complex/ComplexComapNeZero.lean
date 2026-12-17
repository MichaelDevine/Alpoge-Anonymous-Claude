module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.Complex.LinIndepComplexLt
public import Proofs.Weierstrass.WeierstrassLinIndepComplex

@[expose] public section

namespace AuxNs3019

theorem ne_zero_of_complex_lem_86 {L₁ L₂ : PeriodPair}
    (aux_sym_9899 : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ aux_decl_480 L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ aux_decl_480 L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ aux_decl_480 L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := weierstrass_iff_of_complex_lem_2 L₂ hα0
  obtain ⟨n, hn, aux_sym_6924⟩ := complex_lt_lem_19 (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have aux_sym_1930 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 aux_sym_1930
  have hint : ∀ β ∈ aux_decl_480 L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := aux_sym_9899 (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := aux_sym_6924 _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((aux_decl_480 L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have h_step_32274 : k₀ ∈ (aux_decl_480 L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using h_step_32274, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have h_step_37941 : (n : ℤ) ∈ (aux_decl_480 L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at h_step_37941
    obtain ⟨m, hm⟩ := h_step_37941
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have h_step_19345 : k ∈ (aux_decl_480 L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at h_step_19345
    obtain ⟨m, rfl⟩ := h_step_19345
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end AuxNs3019
