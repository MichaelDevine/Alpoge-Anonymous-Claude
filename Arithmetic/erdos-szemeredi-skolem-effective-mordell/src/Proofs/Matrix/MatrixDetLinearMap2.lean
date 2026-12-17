module
public import Proofs.Matrix.MatrixDetLinearMap12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open aux_sym_5167.AuxStruct51

def AuxStruct158.aux_sym_169 (g M : ℕ) : AuxStruct158 g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  fld_2967 := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  aux_sym_4023 := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  fld_424 := Equiv.refl _
  exponent := fun _ => 0
  fld_377 := 0
  fld_849 := 0
  fld_809 := fun _ _ h => h
  fld_1841 := fun _ _ h => h
  aux_sym_3965 := fun _ _ _ => by simp
  aux_sym_10466 := fun _ _ _ => by simp
  det_linear_map_fld := fun _ => by simp

theorem AuxStruct158.of_matrix_complex_lem_58 {M : ℕ} (Γ : AuxStruct158 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : AuxNs1421 (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := eq_of_matrix_complex_lem_290 hτ 1
  have h : AuxNs1421 (matrixDef_67 (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.fld_2967 x, hx] at h

def AuxStruct158.comp {M : ℕ} (Γ₂ Γ₁ : AuxStruct158 g M) : AuxStruct158 g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  fld_2967 := fun x => by
    have h : matrixDef_67 (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (matrixDef_67 (Γ₁.map x.1)) :=
      Γ₂.fld_2967 ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.fld_2967 x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (matrixDef_67 (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.fld_2967 x, mul_assoc]
  aux_sym_4023 := fun τ hτ => mul_ne_zero (Γ₁.aux_sym_4023 τ hτ) (Γ₂.aux_sym_4023 _ (Γ₁.of_matrix_complex_lem_58 hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  fld_424 := Γ₁.fld_424.trans Γ₂.fld_424
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  fld_377 := Γ₁.fld_377 + Γ₂.fld_377
  fld_849 := Γ₁.fld_849 + Γ₂.fld_849
  fld_809 := fun a s h => Γ₂.fld_809 _ _ (Γ₁.fld_809 a s h)
  fld_1841 := fun a b h => Γ₂.fld_1841 _ _ (Γ₁.fld_1841 a b h)
  aux_sym_3965 := fun τ hτ a => by
    rw [Γ₁.aux_sym_3965 τ hτ a, Γ₂.aux_sym_3965 _ (Γ₁.of_matrix_complex_lem_58 hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  aux_sym_10466 := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.aux_sym_10466 τ hτ E, Γ₂.aux_sym_10466 _ (Γ₁.of_matrix_complex_lem_58 hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  det_linear_map_fld := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((aux_sym_1936 g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((aux_sym_1936 g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) =
        auxDef_11426 M ^ Γ₂.fld_377 * Γ₂.factor (matrixDef_67 (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.det_linear_map_fld ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.det_linear_map_fld x,
      Γ₁.fld_2967 x]
    simp only [pow_add, mul_pow]
    ring

theorem AuxStruct158.aux_eq_lem_16459 (g M : ℕ) : (AuxStruct158.aux_sym_169 g M).act = fun τ => τ := rfl

theorem AuxStruct158.aux_eq_lem_6352 {M : ℕ} (Γ₂ Γ₁ : AuxStruct158 g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end aux_sym_5167.aux_sym_6953
