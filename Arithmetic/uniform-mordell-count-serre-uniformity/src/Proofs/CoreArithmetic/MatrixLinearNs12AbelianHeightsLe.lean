module
public import Proofs.AbelianHeights.MatrixLinearNs12ZmodMatrixPrime

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace CoreArithmeticNs3026

private def IsAbelianHeightsLePred4 (m : ℕ) : ℕ := 2 ^ m

private lemma core_arithmetic_le_lem_6210 (m : ℕ) (h : 5 ≤ m) : 20 ≤ IsAbelianHeightsLePred4 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma matrix_prime_zmod_le_lem_2 : 20 ≤ abelianHeightsDef_344 := core_arithmetic_le_lem_6210 (2 ^ 160) (by norm_num)

private lemma core_arithmetic_eq_of_matrix_prime_lem_26 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zmodMatrixPrimeDef ρ S (fun y => c * φ y) x = c * zmodMatrixPrimeDef ρ S φ x := by
  simp only [zmodMatrixPrimeDef, matrixZmodDef_28, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma core_arithmetic_eq_of_matrix_prime_lem_6 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zmodMatrixPrimeDef ρ S (fun y => φ y * c) x = zmodMatrixPrimeDef ρ S φ x * c := by
  simp only [zmodMatrixPrimeDef, matrixZmodDef_28, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end CoreArithmeticNs3026

open CoreArithmeticNs3026 in
theorem core_arithmetic_le_lem_3980 : CoreArithmeticNs3026 := by
  intro h_step_hyp_9402 h_step_hyp_50420 h_step_hyp_38050 h_step_hyp_42802 h_step_hyp_41468 h_step_hyp_15928 h_step_hyp_35526 h_step_hyp_7926 h_step_hyp_53560 hMod hInt h_step_hyp_17296 h_step_hyp_53430
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ h_finrank_le_hyp_52 hType hκ hρ hμ hf hζ h_step_hyp_49662 coeff_ne_zero_of_val_lem
  have h_le_hyp_11598 : 20 ≤ p := matrix_prime_zmod_le_lem_2.trans h_finrank_le_hyp_52
  obtain ⟨L, _, _, _, h_eq_hyp_6866, z, hcyc, h_eq_hyp_1154, hz⟩ := h_step_hyp_9402 F p ρ H ι f ζ hρ hζ h_step_hyp_49662
  have h_eq_hyp_9734 : (fun y => ι (f y)) = fun y => μ ^ k * contDef_28 κ s τ y := funext hf
  have h_step_hyp_46074 : IsMatrixPrimePropPred W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨h_eq_hyp_6866, τ, μ, ?_, fun x => ?_⟩
    · rw [h_eq_hyp_1154, h_eq_hyp_1154]
      exact hμ
    · rw [hz x, h_eq_hyp_9734, core_arithmetic_eq_of_matrix_prime_lem_26]
  obtain ⟨x, hx⟩ : ∃ x, zmodMatrixPrimeDef ρ (Finset.univ.filter (· ∈ H)) (matrixDef_484 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, h_eq_hyp_9734, core_arithmetic_eq_of_matrix_prime_lem_26] at h1
    have h2 : zmodMatrixPrimeDef ρ (Finset.univ.filter (· ∈ H)) (contDef_28 κ s τ) x =
        zmodMatrixPrimeDef ρ (Finset.univ.filter (· ∈ H)) (matrixDef_484 κ τ) x * ModularForm.eta τ ^ s :=
      core_arithmetic_eq_of_matrix_prime_lem_6 ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have cardDef_78 := h_step_hyp_38050 hInt (h_step_hyp_50420 hMod (h_step_hyp_41468 hMod))
  have convexMeasureDef_844 := h_step_hyp_42802 hMod h_step_hyp_17296 h_step_hyp_53430 (h_step_hyp_41468 hMod) h_step_hyp_15928 h_step_hyp_35526 h_step_hyp_7926 h_step_hyp_53560
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => cardDef_78 F W p n s k κ ρ _ L z hΔ h_le_hyp_11598 hType hκ hρ hcyc h_step_hyp_46074 w x,
    fun σ => convexMeasureDef_844 F W p n s k κ ρ _ L z hΔ h_finrank_le_hyp_52 hType hκ hρ h_step_hyp_46074 σ x⟩

end Arithmetic2.Variants.MatrixLinearNs12
