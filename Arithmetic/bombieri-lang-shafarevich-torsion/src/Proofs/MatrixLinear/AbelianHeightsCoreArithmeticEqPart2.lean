module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic2.PolynomialRingsNs260

def MatrixLinearNs1210.core_arithmetic_eq_lem_114 (g M : ℕ) : MatrixLinearNs1210 g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  prop_fld_2376 := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  polynomial_rings_ne_zero_lem_186 := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  val_fld_912 := Equiv.refl _
  exponent := fun _ => 0
  val_fld_808 := 0
  val_fld_1910 := 0
  prop_fld_594 := fun _ _ h => h
  prop_fld_1462 := fun _ _ h => h
  sum_eq_of_matrix_lem_112 := fun _ _ _ => by simp
  matrix_det_eq_lem_366 := fun _ _ _ => by simp
  det_deriv_eq_fld := fun _ => by simp

theorem MatrixLinearNs1210.matrix_linear_prop_of_matrix_lem_144 {M : ℕ} (Γ : MatrixLinearNs1210 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : Siegel (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ 1
  have h : Siegel (matrixDef_182 (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.prop_fld_2376 x, hx] at h

def MatrixLinearNs1210.comp {M : ℕ} (Γ₂ Γ₁ : MatrixLinearNs1210 g M) : MatrixLinearNs1210 g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  prop_fld_2376 := fun x => by
    have h : matrixDef_182 (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (matrixDef_182 (Γ₁.map x.1)) :=
      Γ₂.prop_fld_2376 ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.prop_fld_2376 x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (matrixDef_182 (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.prop_fld_2376 x, mul_assoc]
  polynomial_rings_ne_zero_lem_186 := fun τ hτ => mul_ne_zero (Γ₁.polynomial_rings_ne_zero_lem_186 τ hτ) (Γ₂.polynomial_rings_ne_zero_lem_186 _ (Γ₁.matrix_linear_prop_of_matrix_lem_144 hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  val_fld_912 := Γ₁.val_fld_912.trans Γ₂.val_fld_912
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  val_fld_808 := Γ₁.val_fld_808 + Γ₂.val_fld_808
  val_fld_1910 := Γ₁.val_fld_1910 + Γ₂.val_fld_1910
  prop_fld_594 := fun a s h => Γ₂.prop_fld_594 _ _ (Γ₁.prop_fld_594 a s h)
  prop_fld_1462 := fun a b h => Γ₂.prop_fld_1462 _ _ (Γ₁.prop_fld_1462 a b h)
  sum_eq_of_matrix_lem_112 := fun τ hτ a => by
    rw [Γ₁.sum_eq_of_matrix_lem_112 τ hτ a, Γ₂.sum_eq_of_matrix_lem_112 _ (Γ₁.matrix_linear_prop_of_matrix_lem_144 hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  matrix_det_eq_lem_366 := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.matrix_det_eq_lem_366 τ hτ E, Γ₂.matrix_det_eq_lem_366 _ (Γ₁.matrix_linear_prop_of_matrix_lem_144 hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  det_deriv_eq_fld := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((absDef_104 g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((absDef_104 g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) =
        matrixLinearDef_1310 M ^ Γ₂.val_fld_808 * Γ₂.factor (matrixDef_182 (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.det_deriv_eq_fld ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.det_deriv_eq_fld x,
      Γ₁.prop_fld_2376 x]
    simp only [pow_add, mul_pow]
    ring

theorem MatrixLinearNs1210.matrix_linear_eq_lem_13962 (g M : ℕ) : (MatrixLinearNs1210.core_arithmetic_eq_lem_114 g M).act = fun τ => τ := rfl

theorem MatrixLinearNs1210.matrix_linear_eq_lem_5340 {M : ℕ} (Γ₂ Γ₁ : MatrixLinearNs1210 g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end Arithmetic2.AbelianHeights
