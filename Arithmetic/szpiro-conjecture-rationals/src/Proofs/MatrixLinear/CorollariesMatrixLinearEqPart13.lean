module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma matrix_linear_eq_lem_12372 (A B : SL(2, ℤ)) :
    (A * B⁻¹) 1 0 = A 1 0 * B 1 1 - A 1 1 * B 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma matrix_linear_eq_lem_7876 (β : SL(2, ℤ)) (j : ℕ) :
    (β * ModularGroup.T ^ j) 1 0 = β 1 0 ∧ (β * ModularGroup.T ^ j) 1 1 = β 1 0 * j + β 1 1 := by
  have hT := ModularGroup.coe_T_zpow (j : ℤ)
  rw [zpow_natCast] at hT
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (j : ℤ); 0, 1] from hT]
  simp

private lemma zmod_iff_lem_44 (M : ℕ) (A : SL(2, ℤ)) : A ∈ Gamma0 M ↔ (M : ℤ) ∣ A 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem matrix_linear_eq_lem_12766 : IsPrimeSumMemPred2 := by
  intro N p g β hp h_step_hyp_49946 h_step_hyp_48100 h_le_hyp_620 hg γ hγ
  have diff_det_eq_of_matrix_lem_6 : β 0 0 * β 1 1 - β 0 1 * β 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact β.2
  have h_dvd_hyp_62 : ¬ (p : ℤ) ∣ N := by
    rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := h_le_hyp_620
    rw [h_step_hyp_49946, h_step_hyp_48100, hm, hk] at diff_det_eq_of_matrix_lem_6
    have h1 : (p : ℤ) ∣ 1 := ⟨m + β 0 1 * k, by linear_combination -diff_det_eq_of_matrix_lem_6⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (p : ℤ) N := (Irreducible.coprime_iff_not_dvd hpp.irreducible).mpr h_dvd_hyp_62
  have hdvd : ∀ A : SL(2, ℤ), A ∈ Gamma0 (p * N) ↔ (p : ℤ) ∣ A 1 0 ∧ (N : ℤ) ∣ A 1 0 := by
    intro A
    rw [zmod_iff_lem_44]
    push_cast
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hcop.mul_dvd h.1 h.2⟩
  have : Fact p.Prime := ⟨hp⟩
  let rep : Option (Fin p) → SL(2, ℤ) := fun i => i.elim 1 (fun j => β * ModularGroup.T ^ (j : ℕ))
  have h_step_hyp_4770 : rep none = 1 := rfl
  have h_step_hyp_10144 : ∀ j : Fin p, rep (some j) = β * ModularGroup.T ^ (j : ℕ) := fun _ => rfl
  have hrep : ∀ i, rep i ∈ Gamma0 N := by
    rintro (_ | j)
    · exact (Gamma0 N).one_mem
    · rw [zmod_iff_lem_44]
      simp only [h_step_hyp_10144, matrix_linear_eq_lem_7876, h_step_hyp_48100]
      exact dvd_neg.mpr dvd_rfl
  have hsep : ∀ i i', rep i * (rep i')⁻¹ ∈ Gamma0 (p * N) → i = i' := by
    intro i i' hii'
    obtain ⟨h, -⟩ := (hdvd _).mp hii'
    rw [matrix_linear_eq_lem_12372] at h
    rcases i with _ | j <;> rcases i' with _ | j'
    · rfl
    · simp [h_step_hyp_4770, h_step_hyp_10144, matrix_linear_eq_lem_7876, h_step_hyp_48100] at h
      exact absurd h h_dvd_hyp_62
    · simp [h_step_hyp_4770, h_step_hyp_10144, matrix_linear_eq_lem_7876, h_step_hyp_48100] at h
      exact absurd h h_dvd_hyp_62
    · simp only [h_step_hyp_10144, matrix_linear_eq_lem_7876, h_step_hyp_48100] at h
      have h' : (p : ℤ) ∣ N * (N * (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ))) := by
        convert h using 1; ring
      rcases hpp.dvd_or_dvd h' with h2 | h2
      · exact absurd h2 h_dvd_hyp_62
      rcases hpp.dvd_or_dvd h2 with h3 | h3
      · exact absurd h3 h_dvd_hyp_62
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.mpr ⟨by omega, by omega⟩)
      exact congrArg some (Fin.ext (by omega))
  have hex : ∀ δ ∈ Gamma0 N, ∃ i, δ * (rep i)⁻¹ ∈ Gamma0 (p * N) := by
    intro δ hδ
    rw [zmod_iff_lem_44] at hδ
    by_cases hc : (p : ℤ) ∣ δ 1 0
    · exact ⟨none, by rw [h_step_hyp_4770, inv_one, mul_one, hdvd]; exact ⟨hc, hδ⟩⟩
    have hc' : ((δ 1 0 : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let j : Fin p := ⟨(((δ 1 1 : ℤ) : ZMod p) * ((δ 1 0 : ℤ) : ZMod p)⁻¹).val, ZMod.val_lt _⟩
    refine ⟨some j, ?_⟩
    rw [hdvd, matrix_linear_eq_lem_12372]
    simp only [h_step_hyp_10144, matrix_linear_eq_lem_7876, h_step_hyp_48100]
    refine ⟨?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h_step_hyp_13094 : ((β 1 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h_le_hyp_620
      have hj : (((j : ℕ) : ℤ) : ZMod p) = ((δ 1 1 : ℤ) : ZMod p) * ((δ 1 0 : ℤ) : ZMod p)⁻¹ := by
        rw [Int.cast_natCast]
        exact ZMod.natCast_zmod_val _
      rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_mul, h_step_hyp_13094, hj]
      push_cast
      linear_combination (-(N : ZMod p) * ((δ 1 1 : ℤ) : ZMod p)) * mul_inv_cancel₀ hc'
    · exact dvd_sub (dvd_mul_of_dvd_left hδ _) (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _)
  have hsum : g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) =
      ∑ i : Option (Fin p), g ∣[(2 : ℤ)] rep i := by
    rw [Fintype.sum_option, h_step_hyp_4770, SlashAction.slash_one, Finset.sum_range]
    rfl
  rw [hsum, SlashAction.sum_slash]
  choose f hf using fun i => hex _ (mul_mem (hrep i) hγ)
  have h_abs_hyp_36 : ∀ i, (g ∣[(2 : ℤ)] rep i) ∣[(2 : ℤ)] γ = g ∣[(2 : ℤ)] rep (f i) := by
    intro i
    rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (rep i * γ) (rep (f i)),
      SlashAction.slash_mul, hg _ (hf i)]
  have hinj : Function.Injective f := by
    intro i i' h
    apply hsep
    have hmem := mul_mem (hf i) (inv_mem (hf i'))
    rw [h] at hmem
    convert hmem using 1
    group
  simp_rw [h_abs_hyp_36]
  exact Equiv.sum_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
    (fun i => g ∣[(2 : ℤ)] rep i)

end Corollaries
