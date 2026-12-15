module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart21
public import Proofs.MatrixLinear.AbelianHeightsCardEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def MatrixLinearNs1210.IsMatrixLinearEqPred2 {M : ℕ} (Γ Γ' : MatrixLinearNs1210 g M) : MatrixLinearNs1210 g M :=
  have hact : ∀ τ, Siegel τ → Siegel (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ 1
    rw [← hy, ← Γ'.prop_fld_2376 y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    prop_fld_2376 := fun x => by
      rw [Function.comp_apply, Γ.prop_fld_2376 ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.prop_fld_2376 x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.prop_fld_2376 x, mul_assoc]
    polynomial_rings_ne_zero_lem_186 := fun τ hτ => mul_ne_zero (Γ'.polynomial_rings_ne_zero_lem_186 τ hτ) (Γ.polynomial_rings_ne_zero_lem_186 _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    val_fld_912 := Γ'.val_fld_912.trans Γ.val_fld_912
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    val_fld_808 := Γ'.val_fld_808 + Γ.val_fld_808
    val_fld_1910 := Γ'.val_fld_1910 + Γ.val_fld_1910
    prop_fld_594 := fun a s h => Γ.prop_fld_594 _ _ (Γ'.prop_fld_594 a s h)
    prop_fld_1462 := fun a b h => Γ.prop_fld_1462 _ _ (Γ'.prop_fld_1462 a b h)
    sum_eq_of_matrix_lem_112 := fun τ hτ a => by
      rw [Γ'.sum_eq_of_matrix_lem_112 τ hτ a, Γ.sum_eq_of_matrix_lem_112 _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    matrix_det_eq_lem_366 := fun τ hτ E => by
      rw [Γ'.matrix_det_eq_lem_366 τ hτ E, Γ.matrix_det_eq_lem_366 _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    det_deriv_eq_fld := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((absDef_104 g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((absDef_104 g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.det_deriv_eq_fld x,
        Γ.det_deriv_eq_fld ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.prop_fld_2376 x, pow_add, mul_pow]
      ring }

theorem MatrixLinearNs1210.matrix_linear_eq_lem_13928 {M : ℕ} (Γ Γ' : MatrixLinearNs1210 g M) (F : combinatoricsGraphDef_64 g) :
    (Γ.IsMatrixLinearEqPred2 Γ').matrixLinearDef_40 F = Γ'.matrixLinearDef_40 (Γ.matrixLinearDef_40 F) :=
  rfl

private theorem inj_ne_zero_lem_18 (M : ℕ) : matrixLinearDef_1310 M ≠ 0 := exp_ne_zero _

theorem MatrixLinearNs1210.inj_eq_lem_470 {M : ℕ} (Γ : MatrixLinearNs1210 g M) : Function.Injective Γ.matrixLinearDef_40 := by
  refine (injective_iff_map_eq_zero Γ.matrixLinearDef_40).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  let x : absDef_104 g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) ≠ 0
    rw [Γ.det_deriv_eq_fld x]
    exact mul_ne_zero (pow_ne_zero _ (inj_ne_zero_lem_18 M)) (pow_ne_zero _ (Γ.polynomial_rings_ne_zero_lem_186 _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((absDef_104 g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, MatrixLinearNs2920.extend_2 G (Γ.map y) = 0 := by
    filter_upwards [(absDef_104 g).isOpen.mem_nhds x.2] with y hy
    rw [MatrixLinearNs2920.matrix_linear_eq_lem_10724 G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : combinatoricsGraphDef_64 g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), MatrixLinearNs2920.extend_2 G z = 0 := by
    rw [← hn]
    exact hz
  refine MatrixLinearNs2920.matrix_linear_eq_zero_of_convex_lem
    (fun y hy z hz a b ha hb hab => convex_matrix_abs_prop_lem hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← MatrixLinearNs2920.matrix_linear_eq_lem_10724 G y, hy]
  exact hz

theorem MatrixLinearNs1210.matrix_linear_prop_lem_1490 {M d : ℕ} (Γ : MatrixLinearNs1210 g M) {F : combinatoricsGraphDef_64 g}
    (hF : WittSubspaceNs1122 d F) : WittSubspaceNs1122 d (Γ.matrixLinearDef_40 F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.prop_fld_2376 x, mul_pow, mul_assoc]

theorem MatrixLinearNs1210.norm_eq_lem_76 {M : ℕ} (Γ : MatrixLinearNs1210 g M) (x : absDef_104 g) :
    ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (matrixSumMatrixDef_10 M a).1 x‖ := by
  have hr : ‖matrixLinearDef_1310 M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [matrixLinearDef_1310, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(matrixSumMatrixDef_10 M a).1 x‖ =
      ‖(matrixSumMatrixDef_10 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : combinatoricsGraphDef_64 g => H.1 x) (Γ.matrix_linear_eq_lem_4808 a)
    change (matrixSumMatrixDef_10 M a).1 x =
      matrixLinearDef_1310 M ^ Γ.exponent a * (matrixSumMatrixDef_10 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (matrixSumMatrixDef_10 M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (matrixSumMatrixDef_10 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end Arithmetic2.AbelianHeights
