module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def complexDef_534 (Φ : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := Φ (γ • τ) - Φ τ

theorem aux_le_lem_3079 {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  simpa using congrArg (ZMod.castHom h (ZMod M)) hγ

theorem aux_le_lem_1729 {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · have h_step_48525 := congrArg (ZMod.castHom h (ZMod M)) h1
    rwa [map_intCast, map_one] at h_step_48525
  · have h2' := congrArg (ZMod.castHom h (ZMod M)) h2
    rwa [map_intCast, map_one] at h2'
  · simpa using congrArg (ZMod.castHom h (ZMod M)) h3

theorem eq_of_subgroup_complex_lem_2 {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, complexDef_534 Φ γ τ = complexDef_534 Φ γ τ') {γ₁ : SL(2, ℤ)} (h₁ : γ₁ ∈ Γ)
    (γ₂ : SL(2, ℤ)) (τ : ℍ) : complexDef_534 Φ (γ₁ * γ₂) τ = complexDef_534 Φ γ₁ τ + complexDef_534 Φ γ₂ τ := by
  have h := hΦ γ₁ h₁ (γ₂ • τ) τ
  simp only [complexDef_534, mul_smul] at h ⊢
  linear_combination h

theorem eq_of_subgroup_complex_lem_6 {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, complexDef_534 Φ γ τ = complexDef_534 Φ γ τ') {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (n : ℤ)
    (τ : ℍ) : complexDef_534 Φ (γ ^ n) τ = n * complexDef_534 Φ γ τ := by
  have hinv : complexDef_534 Φ γ⁻¹ τ = -complexDef_534 Φ γ τ := by
    have h := eq_of_subgroup_complex_lem_2 hΦ hγ γ⁻¹ τ
    rw [mul_inv_cancel, show complexDef_534 Φ 1 τ = 0 by simp [complexDef_534]] at h
    linear_combination -h
  induction n using Int.induction_on with
  | zero => simp [complexDef_534]
  | succ k ih =>
    rw [zpow_add_one, eq_of_subgroup_complex_lem_2 hΦ (zpow_mem hγ _), ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, eq_of_subgroup_complex_lem_2 hΦ (zpow_mem hγ _), ih, hinv]
    push_cast
    ring

theorem sum_eq_of_subgroup_complex_lem_4 {Φ : ℍ → ℂ} {Γ H : Subgroup SL(2, ℤ)} (hH : H ≤ Γ)
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, complexDef_534 Φ γ τ = complexDef_534 Φ γ τ') {ι : Type*} (s : Finset ι)
    (g : ι → SL(2, ℤ)) (hg : ∀ i ∈ s, g i ∈ H) :
    ∃ g' ∈ H, ∀ τ : ℍ, complexDef_534 Φ g' τ = ∑ i ∈ s, complexDef_534 Φ (g i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem H, fun τ => by simp [complexDef_534]⟩
  | @insert i s hi ih =>
    obtain ⟨g', hg', hτ⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self i s)
    refine ⟨g i * g', mul_mem hgi hg', fun τ => ?_⟩
    rw [eq_of_subgroup_complex_lem_2 hΦ (hH hgi), hτ, Finset.sum_insert hi]

end AuxNs3019
