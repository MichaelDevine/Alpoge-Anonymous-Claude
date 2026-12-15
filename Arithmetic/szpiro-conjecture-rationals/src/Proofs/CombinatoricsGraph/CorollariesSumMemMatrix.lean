module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart50
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart28

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem sum_mem_of_matrix_lem_16 {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, IsCoreArithmeticLePred418 Φ γ τ = IsCoreArithmeticLePred418 Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (IsCoreArithmeticLtPred58 h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (IsCoreArithmeticLtPred58 h i τ) =
        h * IsCoreArithmeticLePred418 Φ γ τ + IsCoreArithmeticLePred418 Φ g τ := by
  have h_norm_hyp_6 : Gamma1 N ≤ Gamma1 M := core_arithmetic_le_lem_1194 hMN
  have h_le_hyp_12266 : Gamma0 N ≤ Gamma0 M := zmod_le_lem_28 hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => h_norm_hyp_6 (hδ i).1
  obtain ⟨g, h_le_hyp_15442, h_mem_hyp_3232⟩ :=
    sum_mem_lem_1952 (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, h_le_hyp_15442, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (IsCoreArithmeticLtPred58 h i (γ • τ)) =
      Φ (IsCoreArithmeticLtPred58 h (ρ i) τ) + IsCoreArithmeticLePred418 Φ (δ i * γ⁻¹) τ + IsCoreArithmeticLePred418 Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [core_arithmetic_eq_of_matrix_lem_588 hh (hδ i).2 τ]
    have h1 := core_arithmetic_eq_lem_5870 hΦ hgi γ (IsCoreArithmeticLtPred58 h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (IsCoreArithmeticLtPred58 h (ρ i) τ) τ,
      hΦ _ (h_le_hyp_12266 hγ) (IsCoreArithmeticLtPred58 h (ρ i) τ) τ] at h1
    simp only [IsCoreArithmeticLePred418] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (IsCoreArithmeticLtPred58 h i (γ • τ)) =
      ∑ i : Fin h, Φ (IsCoreArithmeticLtPred58 h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (IsCoreArithmeticLtPred58 h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (IsCoreArithmeticLtPred58 h i τ) = ∑ i : Fin h, Φ (IsCoreArithmeticLtPred58 h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (IsCoreArithmeticLtPred58 h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (IsCoreArithmeticLtPred58 h i τ))).symm
  rw [hsum, hsum', h_mem_hyp_3232 τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Corollaries
