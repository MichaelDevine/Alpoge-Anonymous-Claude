module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixPrimePred4

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace CoreArithmeticNs1456

private def IsAbelianHeightsLePred4 (m : ℕ) : ℕ := 2 ^ m

private lemma core_arithmetic_le_lem_6210 (m : ℕ) (h : 5 ≤ m) : 20 ≤ IsAbelianHeightsLePred4 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma matrix_prime_zmod_le_lem_2 : 20 ≤ abelianHeightsDef_344 := core_arithmetic_le_lem_6210 (2 ^ 160) (by norm_num)

private lemma core_arithmetic_dvd_lem_84 {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma core_arithmetic_eq_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zmodMatrixZmodDef_8 ρ J (fun y => φ y * c) x = zmodMatrixZmodDef_8 ρ J φ x * c := by
  simp only [zmodMatrixZmodDef_8, matrixZmodDef_28, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end CoreArithmeticNs1456

open CoreArithmeticNs1456 in
theorem prime_eq_lem_130 : CoreArithmeticNs1456 := by
  intro h_step_hyp_48250 h_step_hyp_9402 h_step_hyp_38050 h_step_hyp_42802 h_step_hyp_50420 h_step_hyp_41468 h_step_hyp_15928 h_step_hyp_35526 h_step_hyp_7926 h_step_hyp_53560 h_step_hyp_61222 h_step_hyp_36902 hMod hInt h_step_hyp_17296 h_step_hyp_53430
    h_eq_hyp_8870 h_step_hyp_11234 h_sum_hyp_356 h_step_hyp_45462 F _ _ W p hΔ hp h_finrank_le_hyp_52 IsPolyCoeffNatDegLePred6 hN
  have : Fact p.Prime := ⟨hp⟩
  have h_le_hyp_11598 : 20 ≤ p := matrix_prime_zmod_le_lem_2.trans h_finrank_le_hyp_52
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, h_le_hyp_11468⟩ := core_arithmetic_dvd_lem_84 hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : IsPrimeZmodDvdPred p n s k := by
    refine ⟨hn, h_le_hyp_11468, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := h_step_hyp_61222 n hn
  obtain ⟨ρ, hρ⟩ := h_step_hyp_36902 p (by omega)
  rcases h_step_hyp_48250 h_step_hyp_11234 h_sum_hyp_356 h_step_hyp_45462 h_step_hyp_53430 hMod F W p n s k κ ρ hΔ h_finrank_le_hyp_52 IsPolyCoeffNatDegLePred6 hN hType hκ hρ with
    h_step_hyp_47216 | ⟨ι, τ, μ, -, hμ, coeff_ne_zero_of_val_lem⟩
  · exact Or.inl h_step_hyp_47216
  right
  obtain ⟨J, L, _, _, _, h_eq_hyp_6866, z, hcyc, matrix_eq_zero_lem_168, h_eq_hyp_1154, hz⟩ :=
    h_step_hyp_9402 h_eq_hyp_8870 F W p n s k κ ρ ι τ μ hΔ h_le_hyp_11598 hType hκ hρ hμ hN
  have h_step_hyp_46074 : IsMatrixPrimePropPred4 W p s k κ ρ J z := by
    refine ⟨h_eq_hyp_6866, τ, μ, ?_, hz⟩
    rw [h_eq_hyp_1154, h_eq_hyp_1154]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, zmodMatrixZmodDef_8 ρ J (matrixDef_484 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem J matrix_eq_zero_lem_168 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x = zmodMatrixZmodDef_8 ρ J (matrixDef_484 κ τ) x * ModularForm.eta τ ^ s :=
      core_arithmetic_eq_of_matrix_prime_lem ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have cardDef_78 := h_step_hyp_38050 hInt (h_step_hyp_50420 hMod (h_step_hyp_41468 hMod))
  have convexMeasureDef_844 := h_step_hyp_42802 hMod h_step_hyp_17296 h_step_hyp_53430 (h_step_hyp_41468 hMod) h_step_hyp_15928 h_step_hyp_35526 h_step_hyp_7926 h_step_hyp_53560
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => cardDef_78 F W p n s k κ ρ J L z hΔ h_le_hyp_11598 hType hκ hρ hcyc h_step_hyp_46074 w x,
    fun σ => convexMeasureDef_844 F W p n s k κ ρ J L z hΔ h_finrank_le_hyp_52 hType hκ hρ h_step_hyp_46074 σ x⟩

end Arithmetic2.Variants.MatrixLinearNs12
