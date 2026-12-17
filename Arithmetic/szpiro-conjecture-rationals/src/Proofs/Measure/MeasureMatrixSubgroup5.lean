module
public import Proofs.Measure.MeasureMatrixZmod7
public import Proofs.Measure.MeasureMatrixRingHomEq
public import Proofs.Measure.MeasureMatrixDetLt
public import Proofs.Measure.MeasureMatrixDetEqZero

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem aux_lem_16703 : auxDef_12479 := by
  intro h_step_19766 h_step_20964 M p f a hp hf aux_sym_4153 hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := h_step_20964 M p f a 0 hp hf aux_sym_4153 (by simpa using hap)
  by_cases h_step_13302 : p ∣ N
  · obtain ⟨K, rfl⟩ := h_step_13302
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr h_step_13302)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have h_step_45916 : β 0 0 = 1 := rfl
  have h_step_10953 : β 1 0 = -N := rfl
  have h_step_42089 : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have h_step_35014 : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [h_step_10953]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] matrixDef_349 p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have h_step_27853 : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have h_step_30961 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := aux_lem_29636 β h_step_35014 h_step_42089 hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, eq_of_complex_lem_58 _ h_step_27853 h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact finset_sum_eq_zero_of_prime_lem hp f a hf hap
  have h_step_13374 := h_step_19766 N p g β hp h_step_45916 h_step_10953 h_step_42089 h_step_30961
  simp only [hsum, add_zero] at h_step_13374
  have h_step_17464 : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have h_step_22992 : β ∈ Gamma0 N := by
    rw [Gamma0_mem, h_step_10953]
    simp
  have h_step_26337 : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← h_step_17464, SlashAction.slash_mul]
      _ = g := h_step_13374 _ (Subgroup.mul_mem _ h_step_22992 h_step_26337)
      _ = h := by rw [← h_step_17464, h_step_13374 _ h_step_22992]
  exact aux_sym_4153 (eq_zero_of_prime_lem_12 hp f a hf hT)

end AuxNs3019
