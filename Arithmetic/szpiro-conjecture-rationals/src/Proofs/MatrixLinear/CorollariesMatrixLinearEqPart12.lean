module
public import Proofs.ConvexMeasure.CorollariesConvexMeasureDvdPart2
public import Proofs.MatrixLinear.CorollariesMatrixLinearDvdPart2
public import Proofs.MatrixLinear.CorollariesMatrixDetLt
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart16

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem matrix_linear_eq_lem_7138 : IsConvexMeasureEqPred218 := by
  intro h_le_hyp_5486 h_step_hyp_23672 M p f a hp hf polynomial_rings_lt_lem_106 hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := h_step_hyp_23672 M p f a 0 hp hf polynomial_rings_lt_lem_106 (by simpa using hap)
  by_cases h_dvd_hyp_62 : p ∣ N
  · obtain ⟨K, rfl⟩ := h_dvd_hyp_62
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr h_dvd_hyp_62)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have h_ne_zero_hyp_1696 : β 0 0 = 1 := rfl
  have h_le_hyp_2972 : β 1 0 = -N := rfl
  have h_step_hyp_47598 : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have h_le_hyp_9822 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [h_le_hyp_2972]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] matrixDetDef_92 p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have h_step_hyp_31584 : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have h_le_hyp_8646 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := convex_measure_dvd_lem_6 β h_le_hyp_9822 h_step_hyp_47598 hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, matrix_linear_dvd_lem_4 _ h_step_hyp_31584 h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact sum_eq_zero_of_prime_lem_2 hp f a hf hap
  have h_eq_hyp_2338 := h_le_hyp_5486 N p g β hp h_ne_zero_hyp_1696 h_le_hyp_2972 h_step_hyp_47598 h_le_hyp_8646
  simp only [hsum, add_zero] at h_eq_hyp_2338
  have h_lt_hyp_672 : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have h_mem_hyp_1822 : β ∈ Gamma0 N := by
    rw [Gamma0_mem, h_le_hyp_2972]
    simp
  have h_step_hyp_29812 : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← h_lt_hyp_672, SlashAction.slash_mul]
      _ = g := h_eq_hyp_2338 _ (Subgroup.mul_mem _ h_mem_hyp_1822 h_step_hyp_29812)
      _ = h := by rw [← h_lt_hyp_672, h_eq_hyp_2338 _ h_mem_hyp_1822]
  exact polynomial_rings_lt_lem_106 (matrix_linear_eq_zero_of_prime_lem_4 hp f a hf hT)

end Corollaries
