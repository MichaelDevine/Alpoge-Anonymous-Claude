module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix39

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace AuxNs5157

private def auxDef_396 (m : ℕ) : ℕ := 2 ^ m

private lemma aux_le_lem_9770 (m : ℕ) (h : 5 ≤ m) : 20 ≤ auxDef_396 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma aux_le_lem_9824 : 20 ≤ auxDef_5059 := aux_le_lem_9770 (2 ^ 160) (by norm_num)

private lemma eq_of_matrix_zmod_lem_91 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodPrimeDef_4 ρ S (fun y => c * φ y) x = c * matrixZmodPrimeDef_4 ρ S φ x := by
  simp only [matrixZmodPrimeDef_4, aux_sym_9481, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma eq_of_matrix_zmod_lem_31 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodPrimeDef_4 ρ S (fun y => φ y * c) x = matrixZmodPrimeDef_4 ρ S φ x * c := by
  simp only [matrixZmodPrimeDef_4, aux_sym_9481, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end AuxNs5157

open AuxNs5157 in
theorem aux_lem_19182 : AuxNs5157 := by
  intro h_step_8254 h_step_44621 h_step_33596 h_step_37792 h_step_36603 h_step_14043 h_step_31320 h_step_6972 h_step_47409 hMod hInt h_step_15261 h_step_47310
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ h_step_16030 hType hκ hρ hμ hf hζ h_step_43967 aux_sym_8036
  have h_step_41701 : 20 ≤ p := aux_le_lem_9824.trans h_step_16030
  obtain ⟨L, _, _, _, h_step_39398, z, hcyc, h_step_6623, hz⟩ := h_step_8254 F p ρ H ι f ζ hρ hζ h_step_43967
  have h_step_55675 : (fun y => ι (f y)) = fun y => μ ^ k * aux_sym_4133 κ s τ y := funext hf
  have h_step_40667 : weierstrassMatrixRingHomDef_2 W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨h_step_39398, τ, μ, ?_, fun x => ?_⟩
    · rw [h_step_6623, h_step_6623]
      exact hμ
    · rw [hz x, h_step_55675, eq_of_matrix_zmod_lem_91]
  obtain ⟨x, hx⟩ : ∃ x, matrixZmodPrimeDef_4 ρ (Finset.univ.filter (· ∈ H)) (aux_sym_5297 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, h_step_55675, eq_of_matrix_zmod_lem_91] at h1
    have h2 : matrixZmodPrimeDef_4 ρ (Finset.univ.filter (· ∈ H)) (aux_sym_4133 κ s τ) x =
        matrixZmodPrimeDef_4 ρ (Finset.univ.filter (· ∈ H)) (aux_sym_5297 κ τ) x * ModularForm.eta τ ^ s :=
      eq_of_matrix_zmod_lem_31 ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have aux_sym_7634 := h_step_33596 hInt (h_step_44621 hMod (h_step_36603 hMod))
  have aux_sym_10283 := h_step_37792 hMod h_step_15261 h_step_47310 (h_step_36603 hMod) h_step_14043 h_step_31320 h_step_6972 h_step_47409
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => aux_sym_7634 F W p n s k κ ρ _ L z hΔ h_step_41701 hType hκ hρ hcyc h_step_40667 w x,
    fun σ => aux_sym_10283 F W p n s k κ ρ _ L z hΔ h_step_16030 hType hκ hρ h_step_40667 σ x⟩

end aux_sym_5167.AuxNs105.aux_sym_66
