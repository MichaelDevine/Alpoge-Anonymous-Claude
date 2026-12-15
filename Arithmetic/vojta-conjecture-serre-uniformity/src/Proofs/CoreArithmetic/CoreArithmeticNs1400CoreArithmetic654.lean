module
public import Proofs.WittSubspace.MatrixLinearNs12MvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.Variants.MatrixLinearNs12.CoreArithmeticNs1400

open Corollaries UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def coreArithmeticDef_654 (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma core_arithmetic_eq_lem_434 (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = coreArithmeticDef_654 γ τ := by
  simp [coreArithmeticDef_654, ModularGroup.denom_apply]

lemma core_arithmetic_ne_zero_lem_138 (γ : SL(2, ℤ)) (τ : ℍ) : coreArithmeticDef_654 γ τ ≠ 0 := by
  rw [← core_arithmetic_eq_lem_434]
  exact denom_ne_zero _ τ

lemma core_arithmetic_eq_lem_3012 (α β : SL(2, ℤ)) (τ : ℍ) :
    coreArithmeticDef_654 (α * β) τ = coreArithmeticDef_654 α (β • τ) * coreArithmeticDef_654 β τ := by
  have hβ := core_arithmetic_ne_zero_lem_138 β τ
  have hz : ((β • τ : ℍ) : ℂ) * coreArithmeticDef_654 β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [coreArithmeticDef_654] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [coreArithmeticDef_654, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma core_arithmetic_eq_lem_19148 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    wittSubspaceDef_640 γ F x = F (γ • x.1, x.2 / coreArithmeticDef_654 γ x.1) := rfl

lemma core_arithmetic_eq_lem_9510 (F : ℍ × ℂ → ℂ) : wittSubspaceDef_640 1 F = F := by
  funext x
  simp [core_arithmetic_eq_lem_19148, coreArithmeticDef_654]

lemma core_arithmetic_eq_lem_21080 (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    wittSubspaceDef_640 (α * β) F = wittSubspaceDef_640 β (wittSubspaceDef_640 α F) := by
  funext x
  simp only [core_arithmetic_eq_lem_19148, mul_smul, core_arithmetic_eq_lem_3012, div_div, mul_comm]

end Arithmetic2.Variants.MatrixLinearNs12.CoreArithmeticNs1400

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries UpperHalfPlane Matrix CongruenceSubgroup CoreArithmeticNs1400
open scoped MatrixGroups ModularForm

theorem core_arithmetic_mem_lem_1052 : CoreArithmeticNs1400 := by
  intro h_step_hyp_46282 h_step_hyp_21922 hInv h_step_hyp_40140 N ι _ k g σ u hN hk h_mem_hyp_2074 hσ c₄ c₆ τ τ' μ μ' absDef_164 h_step_hyp_48954
  have hstab : ∀ F ∈ wittSubspaceDef_374 k (fun i => g i), ∀ γ : SL(2, ℤ),
      wittSubspaceDef_640 γ F ∈ wittSubspaceDef_374 k (fun i => g i) ∧ (γ ∈ Gamma N → wittSubspaceDef_640 γ F = F) :=
    h_step_hyp_21922 N ι k g hN h_mem_hyp_2074
  let B := wittSubspaceDef_374 k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨wittSubspaceDef_640 γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change wittSubspaceDef_640 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, core_arithmetic_eq_lem_9510])
      mul_smul := fun α β b => Subtype.ext (by
        change wittSubspaceDef_640 (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = wittSubspaceDef_640 α⁻¹ (wittSubspaceDef_640 β⁻¹ b)
        rw [_root_.mul_inv_rev, core_arithmetic_eq_lem_21080])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have supp_deg_mem_lem : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = wittSubspaceDef_640 γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, h_step_hyp_36546, h_step_hyp_13228⟩ := h_step_hyp_40140 N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have matrixLinearDef_1304 : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have h_step_hyp_48690 : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), wittSubspaceDef_640 γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [supp_deg_mem_lem] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {wittSubspaceDef_266 k (fun i => g i) (.inr 0), wittSubspaceDef_266 k (fun i => g i) (.inr 1)}
    have h_step_hyp_6472 : B.val '' s = {mvpolyPolySuppDef_28 4 ModularForm.E₄, mvpolyPolySuppDef_28 6 ModularForm.E₆} := by
      simp [s, wittSubspaceDef_266, wittSubspaceDef_52]
    rw [← h_step_hyp_6472, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have h_le_hyp_12374 : c = b := Subtype.val_injective hcb
    subst h_le_hyp_12374
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [h_step_hyp_36546, hψ, ← absDef_164.2.1, h_step_hyp_48954.2.1]
        simp [wittSubspaceDef_266, wittSubspaceDef_52, mvpolyPolySuppDef_28]
      · change φ _ = ψ _
        rw [h_step_hyp_13228, hψ, ← absDef_164.2.2, h_step_hyp_48954.2.2]
        simp [wittSubspaceDef_266, wittSubspaceDef_52, mvpolyPolySuppDef_28]
    exact hle hc
  obtain ⟨γ, hγ⟩ := h_step_hyp_46282 SL(2, ℤ) (Gamma N) B φ ψ inferInstance matrixLinearDef_1304 h_step_hyp_48690
  refine ⟨γ, fun i => ?_⟩
  have zmodDef_48 := hγ (γ⁻¹ • wittSubspaceDef_266 k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, supp_deg_mem_lem, inv_inv, core_arithmetic_eq_lem_19148] at zmodDef_48
  rw [zmodDef_48]
  simp only [wittSubspaceDef_266, wittSubspaceDef_52, Sum.elim_inl, mvpolyPolySuppDef_28, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      coreArithmeticDef_654 γ τ' from core_arithmetic_eq_lem_434 γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end Arithmetic2.Variants.MatrixLinearNs12
