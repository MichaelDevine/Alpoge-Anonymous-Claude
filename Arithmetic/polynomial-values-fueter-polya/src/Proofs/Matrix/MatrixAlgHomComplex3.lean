module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule46

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs105.aux_sym_66.AuxNs2457

open AuxNs3019 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def complexDef_136 (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma aux_eq_lem_375 (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = complexDef_136 γ τ := by
  simp [complexDef_136, ModularGroup.denom_apply]

lemma aux_ne_zero_lem_192 (γ : SL(2, ℤ)) (τ : ℍ) : complexDef_136 γ τ ≠ 0 := by
  rw [← aux_eq_lem_375]
  exact denom_ne_zero _ τ

lemma aux_eq_lem_2073 (α β : SL(2, ℤ)) (τ : ℍ) :
    complexDef_136 (α * β) τ = complexDef_136 α (β • τ) * complexDef_136 β τ := by
  have hβ := aux_ne_zero_lem_192 β τ
  have hz : ((β • τ : ℍ) : ℂ) * complexDef_136 β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [complexDef_136] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [complexDef_136, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma eq_of_complex_lem_813 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    complexDef_380 γ F x = F (γ • x.1, x.2 / complexDef_136 γ x.1) := rfl

lemma eq_of_complex_lem_396 (F : ℍ × ℂ → ℂ) : complexDef_380 1 F = F := by
  funext x
  simp [eq_of_complex_lem_813, complexDef_136]

lemma eq_of_complex_lem_913 (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    complexDef_380 (α * β) F = complexDef_380 β (complexDef_380 α F) := by
  funext x
  simp only [eq_of_complex_lem_813, mul_smul, aux_eq_lem_2073, div_div, mul_comm]

end aux_sym_5167.AuxNs105.aux_sym_66.AuxNs2457

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 UpperHalfPlane Matrix CongruenceSubgroup AuxNs2457
open scoped MatrixGroups ModularForm

theorem aux_lem_26315 : AuxNs2457 := by
  intro h_step_40869 h_step_19381 hInv h_step_35418 N ι _ k g σ u hN hk h_step_26873 hσ c₄ c₆ τ τ' μ μ' aux_sym_3024 h_step_43319
  have hstab : ∀ F ∈ subalgebraComplexDef k (fun i => g i), ∀ γ : SL(2, ℤ),
      complexDef_380 γ F ∈ subalgebraComplexDef k (fun i => g i) ∧ (γ ∈ Gamma N → complexDef_380 γ F = F) :=
    h_step_19381 N ι k g hN h_step_26873
  let B := subalgebraComplexDef k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨complexDef_380 γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change complexDef_380 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, eq_of_complex_lem_396])
      mul_smul := fun α β b => Subtype.ext (by
        change complexDef_380 (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = complexDef_380 α⁻¹ (complexDef_380 β⁻¹ b)
        rw [_root_.mul_inv_rev, eq_of_complex_lem_913])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have aux_sym_2955 : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = complexDef_380 γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, h_step_32251, h_step_11662⟩ := h_step_35418 N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have aux_sym_8846 : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have h_step_43093 : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), complexDef_380 γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [aux_sym_2955] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {complexDef_144 k (fun i => g i) (.inr 0), complexDef_144 k (fun i => g i) (.inr 1)}
    have h_step_5657 : B.val '' s = {aux_decl_587 4 ModularForm.E₄, aux_decl_587 6 ModularForm.E₆} := by
      simp [s, complexDef_144, complexDef_29]
    rw [← h_step_5657, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have h_step_44413 : c = b := Subtype.val_injective hcb
    subst h_step_44413
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [h_step_32251, hψ, ← aux_sym_3024.2.1, h_step_43319.2.1]
        simp [complexDef_144, complexDef_29, aux_decl_587]
      · change φ _ = ψ _
        rw [h_step_11662, hψ, ← aux_sym_3024.2.2, h_step_43319.2.2]
        simp [complexDef_144, complexDef_29, aux_decl_587]
    exact hle hc
  obtain ⟨γ, hγ⟩ := h_step_40869 SL(2, ℤ) (Gamma N) B φ ψ inferInstance aux_sym_8846 h_step_43093
  refine ⟨γ, fun i => ?_⟩
  have aux_sym_1515 := hγ (γ⁻¹ • complexDef_144 k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, aux_sym_2955, inv_inv, eq_of_complex_lem_813] at aux_sym_1515
  rw [aux_sym_1515]
  simp only [complexDef_144, complexDef_29, Sum.elim_inl, aux_decl_587, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      complexDef_136 γ τ' from aux_eq_lem_375 γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end aux_sym_5167.AuxNs105.aux_sym_66
