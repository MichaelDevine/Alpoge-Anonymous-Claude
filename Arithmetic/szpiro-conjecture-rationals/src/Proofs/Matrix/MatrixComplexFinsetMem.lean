module
public import Proofs.Complex.SubgroupZmodComplex
public import Proofs.Matrix.MatrixComplex18

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem finset_sum_mem_of_matrix_lem_2 {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, complexDef_534 Φ γ τ = complexDef_534 Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (complexDef_398 h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (complexDef_398 h i τ) =
        h * complexDef_534 Φ γ τ + complexDef_534 Φ g τ := by
  have h_step_1785 : Gamma1 N ≤ Gamma1 M := aux_le_lem_1729 hMN
  have h_step_44099 : Gamma0 N ≤ Gamma0 M := aux_le_lem_3079 hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => h_step_1785 (hδ i).1
  obtain ⟨g, h_step_56129, h_step_41797⟩ :=
    sum_eq_of_subgroup_complex_lem_4 (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, h_step_56129, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (complexDef_398 h i (γ • τ)) =
      Φ (complexDef_398 h (ρ i) τ) + complexDef_534 Φ (δ i * γ⁻¹) τ + complexDef_534 Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [eq_of_matrix_lem_611 hh (hδ i).2 τ]
    have h1 := eq_of_subgroup_complex_lem_2 hΦ hgi γ (complexDef_398 h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (complexDef_398 h (ρ i) τ) τ,
      hΦ _ (h_step_44099 hγ) (complexDef_398 h (ρ i) τ) τ] at h1
    simp only [complexDef_534] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (complexDef_398 h i (γ • τ)) =
      ∑ i : Fin h, Φ (complexDef_398 h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (complexDef_398 h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (complexDef_398 h i τ) = ∑ i : Fin h, Φ (complexDef_398 h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (complexDef_398 h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (complexDef_398 h i τ))).symm
  rw [hsum, hsum', h_step_41797 τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end AuxNs3019
