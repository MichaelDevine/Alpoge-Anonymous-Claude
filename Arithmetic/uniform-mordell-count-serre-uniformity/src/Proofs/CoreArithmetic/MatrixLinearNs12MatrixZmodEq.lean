module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace CoreArithmeticNs3916

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem matrix_zmod_eq_lem_62 (φ : (Fin 3 → ZMod p) → ℂ) : matrixZmodDef_28 ρ 1 φ = φ := by
  funext x
  simp only [matrixZmodDef_28, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem core_arithmetic_eq_of_zmod_lem_200 (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : matrixZmodDef_28 ρ g (fun y => c * φ y) x = c * matrixZmodDef_28 ρ g φ x := by
  simp only [matrixZmodDef_28, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem zmod_dvd_lem_14 (g : SL(2, ZMod p)) : matrixZmodDef_28 ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [matrixZmodDef_28]

theorem core_arithmetic_dvd_of_zmod_lem_4 (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * matrixZmodDef_28 ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * matrixZmodDef_28 ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, matrixZmodDef_28, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def CoreArithmeticNs3302 (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem CoreArithmeticNs3302.mul (hm : IsMatrixPrimeZmodEqPred4) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : CoreArithmeticNs3302 ρ k F c γ) (hδ : CoreArithmeticNs3302 ρ k F d δ) : CoreArithmeticNs3302 ρ k F (c * d) (γ * δ) := by
  intro x τ
  have h_eq_hyp_9734 : F x ∣[k] γ = fun τ =>
      c * matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, h_eq_hyp_9734, core_arithmetic_dvd_of_zmod_lem_4]
  simp only [hδ _ τ, core_arithmetic_eq_of_zmod_lem_200, map_mul, hm p ρ]
  ring

theorem CoreArithmeticNs3302.core_arithmetic_eq_lem_90 (hm : IsMatrixPrimeZmodEqPred4) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : CoreArithmeticNs3302 ρ k F 1 γ) : CoreArithmeticNs3302 ρ k F 1 γ⁻¹ := by
  intro x τ
  have h_step_hyp_16948 : ∀ y, F y τ = matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have h_eq_hyp_9734 : F y ∣[k] γ = fun τ =>
        1 * matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, h_eq_hyp_9734, core_arithmetic_dvd_of_zmod_lem_4, one_mul]
  rw [one_mul, show (fun y => F y τ) = matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext h_step_hyp_16948, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    matrix_zmod_eq_lem_62]

theorem core_arithmetic_eq_lem_9150 : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem zmod_exists_lem_44 : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem core_arithmetic_le_lem_50 (hm : IsMatrixPrimeZmodEqPred4) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (coeff_ne_zero_of_val_lem : ∃ x τ, F x τ ≠ 0) (hT : CoreArithmeticNs3302 ρ k F 1 ModularGroup.T) (hS : CoreArithmeticNs3302 ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := coeff_ne_zero_of_val_lem
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [core_arithmetic_eq_lem_9150] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, matrixZmodDef_28 ρ g (matrixZmodDef_28 ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, zmod_exists_lem_44, map_one, matrix_zmod_eq_lem_62]
  obtain ⟨x, hx⟩ : ∃ x, matrixZmodDef_28 ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, zmod_dvd_lem_14] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 matrix_linear_eq_of_mvpoly_poly_lem_444 with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have witt_subspace_eq_zero_lem_174 : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have h_step_hyp_16948 : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [witt_subspace_eq_zero_lem_174, SlashAction.zero_slash] at h_step_hyp_16948
    exact absurd (congrFun h_step_hyp_16948 τ₀) h₀
  · exact sub_eq_zero.1 h

end CoreArithmeticNs3916

open CoreArithmeticNs3916 in
theorem core_arithmetic_eq_lem_15158 (h : IsMatrixPrimeZmodEqPred4) : CoreArithmeticNs3916 := by
  intro p _ k ρ F C coeff_ne_zero_of_val_lem hT hS γ x τ
  have h_le_hyp_13528 : CoreArithmeticNs3302 ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have inj_eq_lem_382 : CoreArithmeticNs3302 ρ k F C ModularGroup.S := hS
  obtain rfl := core_arithmetic_le_lem_50 ρ h coeff_ne_zero_of_val_lem h_le_hyp_13528 inj_eq_lem_382
  have core_arithmetic_eq_lem_7230 : ∀ γ : SL(2, ℤ), CoreArithmeticNs3302 ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact inj_eq_lem_382
      · exact h_le_hyp_13528
    | one =>
      intro x τ
      simp [matrix_zmod_eq_lem_62]
    | mul g g' _ _ hg hg' =>
      have mvpoly_poly_tot_deg_le_lem_206 := hg.mul ρ h hg'
      rwa [one_mul] at mvpoly_poly_tot_deg_le_lem_206
    | inv g _ hg => exact hg.core_arithmetic_eq_lem_90 ρ h
  rw [core_arithmetic_eq_lem_7230 γ x τ, one_mul]

end Arithmetic2.Variants.MatrixLinearNs12
