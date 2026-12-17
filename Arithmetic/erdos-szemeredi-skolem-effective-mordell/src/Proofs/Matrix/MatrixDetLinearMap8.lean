module
public import Proofs.Polynomial.PolyMatrixDet20
public import Proofs.Derivation.DerivationMvpolyMatrixEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def AuxStruct158.linearMapFinsetSumDef {M : ℕ} (Γ Γ' : AuxStruct158 g M) : AuxStruct158 g M :=
  have hact : ∀ τ, AuxNs1421 τ → AuxNs1421 (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := eq_of_matrix_complex_lem_290 hτ 1
    rw [← hy, ← Γ'.fld_2967 y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    fld_2967 := fun x => by
      rw [Function.comp_apply, Γ.fld_2967 ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.fld_2967 x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.fld_2967 x, mul_assoc]
    aux_sym_4023 := fun τ hτ => mul_ne_zero (Γ'.aux_sym_4023 τ hτ) (Γ.aux_sym_4023 _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    fld_424 := Γ'.fld_424.trans Γ.fld_424
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    fld_377 := Γ'.fld_377 + Γ.fld_377
    fld_849 := Γ'.fld_849 + Γ.fld_849
    fld_809 := fun a s h => Γ.fld_809 _ _ (Γ'.fld_809 a s h)
    fld_1841 := fun a b h => Γ.fld_1841 _ _ (Γ'.fld_1841 a b h)
    aux_sym_3965 := fun τ hτ a => by
      rw [Γ'.aux_sym_3965 τ hτ a, Γ.aux_sym_3965 _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    aux_sym_10466 := fun τ hτ E => by
      rw [Γ'.aux_sym_10466 τ hτ E, Γ.aux_sym_10466 _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    det_linear_map_fld := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((aux_sym_1936 g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((aux_sym_1936 g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.det_linear_map_fld x,
        Γ.det_linear_map_fld ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.fld_2967 x, pow_add, mul_pow]
      ring }

theorem AuxStruct158.aux_eq_lem_16436 {M : ℕ} (Γ Γ' : AuxStruct158 g M) (F : aux_sym_765 g) :
    (Γ.linearMapFinsetSumDef Γ').aux_decl_258 F = Γ'.aux_decl_258 (Γ.aux_decl_258 F) :=
  rfl

private theorem aux_ne_zero_lem_805 (M : ℕ) : auxDef_11426 M ≠ 0 := exp_ne_zero _

theorem AuxStruct158.aux_injective_lem_330 {M : ℕ} (Γ : AuxStruct158 g M) : Function.Injective Γ.aux_decl_258 := by
  refine (injective_iff_map_eq_zero Γ.aux_decl_258).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  let x : aux_sym_1936 g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) ≠ 0
    rw [Γ.det_linear_map_fld x]
    exact mul_ne_zero (pow_ne_zero _ (aux_ne_zero_lem_805 M)) (pow_ne_zero _ (Γ.aux_sym_4023 _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((aux_sym_1936 g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, AuxNs6910.aux_sym_383 G (Γ.map y) = 0 := by
    filter_upwards [(aux_sym_1936 g).isOpen.mem_nhds x.2] with y hy
    rw [AuxNs6910.aux_eq_lem_12587 G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : aux_sym_765 g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), AuxNs6910.aux_sym_383 G z = 0 := by
    rw [← hn]
    exact hz
  refine AuxNs6910.eq_zero_of_convex_complex_lem_2
    (fun y hy z hz a b ha hb hab => convex_complex_lem hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← AuxNs6910.aux_eq_lem_12587 G y, hy]
  exact hz

theorem AuxStruct158.aux_lem_20358 {M d : ℕ} (Γ : AuxStruct158 g M) {F : aux_sym_765 g}
    (hF : AuxNs6355 d F) : AuxNs6355 d (Γ.aux_decl_258 F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.fld_2967 x, mul_pow, mul_assoc]

theorem AuxStruct158.norm_eq_lem_29 {M : ℕ} (Γ : AuxStruct158 g M) (x : aux_sym_1936 g) :
    ‖fun a => (aux_sym_3115 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (aux_sym_3115 M a).1 x‖ := by
  have hr : ‖auxDef_11426 M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [auxDef_11426, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(aux_sym_3115 M a).1 x‖ =
      ‖(aux_sym_3115 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : aux_sym_765 g => H.1 x) (Γ.aux_eq_lem_5671 a)
    change (aux_sym_3115 M a).1 x =
      auxDef_11426 M ^ Γ.exponent a * (aux_sym_3115 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (aux_sym_3115 M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (aux_sym_3115 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end aux_sym_5167.aux_sym_6953
