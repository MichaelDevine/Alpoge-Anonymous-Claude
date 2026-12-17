module
public import Proofs.Measure.MeasurableMeasureIntegral66
public import Proofs.Matrix.MatrixZmodComplexEq7
public import Proofs.Matrix.MatrixComplexEq10
public import Proofs.Matrix.MatrixDetComplexEq37
public import Proofs.Matrix.MatrixPrimeCoprime
public import Proofs.Complex.SubgroupPrimeComplexEqZero

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem aux_lem_10697 : auxDef_1535 := by
  intro h_step_19766 M p f a e hp hf ha₁ hpe
  by_contra h_step_41104
  have hp₀ : p ≠ 0 := hp.ne_zero
  have hfM : ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := fun γ hγ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma0]
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have aux_sym_4200 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) :=
    fun τ ↦ by
      convert ModularForm.hasSum_qExpansion (f := f) one_pos hΓ τ using 3 with n
      exact (hf n).symm
  let D : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of, hp₀])
  let A : ℕ → GL (Fin 2) ℝ := fun j ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, (j : ℝ); 0, (p : ℝ)] (by simp [Matrix.det_fin_two_of, hp₀])
  have hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl
  have hA : ∀ j, (A j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := fun _ ↦ rfl
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr h_step_41104
  have h_step_20222 : (p : ℤ) * Nat.gcdA p M + M * Nat.gcdB p M = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  let β : SL(2, ℤ) := ⟨!![1, Nat.gcdB p M; -(M : ℤ), p * Nat.gcdA p M], by
    rw [Matrix.det_fin_two_of]; linear_combination h_step_20222⟩
  have hβ₀ : β 0 0 = 1 := rfl
  have hβ₁ : β 1 0 = -M := rfl
  have h_step_42089 : (p : ℤ) ∣ β 1 1 := ⟨Nat.gcdA p M, rfl⟩
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] D with h_step_45057
  have hg : ∀ γ ∈ Gamma0 (p * M), g ∣[(2 : ℤ)] γ = g := eq_of_matrix_complex_lem_44 hD hfM
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = (e : ℂ) • (f : ℍ → ℂ) := by
    have h_step_12338 : ∀ j : ℕ, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A j :=
      fun j ↦ aux_sym_5030 β j hD (hA j) hβ₀ hβ₁ h_step_42089 hfM
    simp_rw [h_step_12338]
    funext τ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (finset_sum_mem_of_matrix_lem hp₀ aux_sym_4200 A hA τ).unique ?_
    simpa [hpe, mul_assoc] using (aux_sym_4200 τ).mul_left (e : ℂ)
  have h_step_56129 : ∀ γ ∈ Gamma0 M, g ∣[(2 : ℤ)] γ = g := fun γ hγ ↦ by
    have h := h_step_19766 M p g β hp hβ₀ hβ₁ h_step_42089 hg γ hγ
    rw [hsum, SlashAction.add_slash, ModularForm.SL_smul_slash, hfM γ hγ] at h
    exact add_right_cancel h
  obtain ⟨s, hs, hvadd⟩ := eq_of_matrix_prime_lem hp h_step_41104 hD hfM h_step_56129
  have h₁ := coeff_eq_zero_of_prime_lem_2 hp f s hs hvadd
  rw [hf 1] at h₁
  exact ha₁ (by exact_mod_cast h₁)

end AuxNs3019
