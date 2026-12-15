module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open Module

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem sum_le_of_finrank_lin_indep_lem_4 {V ι : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Finite ι] (w : ι → V) (hw : Submodule.span F (Set.range w) = ⊤)
    (n : ℕ) (hn : finrank F V = n) :
    ∃ J : Fin n → ι, LinearIndependent F (w ∘ J) ∧
      ∀ i, ∃ c : Fin n → F, (∀ a, v (c a) ≤ 1) ∧ w i = ∑ a, c a • w (J a) := by
  subst hn
  classical
  obtain ⟨κ, a, ha, h_step_hyp_10998, h_step_hyp_21564⟩ := exists_linearIndependent' F w
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let h_step_hyp_19624 : Basis κ F V := Basis.mk h_step_hyp_21564 (by rw [h_step_hyp_10998, hw])
  let eqv : Fin (finrank F V) ≃ κ := (Fintype.equivFinOfCardEq (finrank_eq_card_basis h_step_hyp_19624).symm).symm
  have h_lin_indep_hyp_94 : LinearIndependent F (w ∘ (a ∘ eqv)) := h_step_hyp_21564.comp eqv eqv.injective
  let matrix_linear_eq_lem_4104 : Basis (Fin (finrank F V)) F V :=
    Basis.mk h_lin_indep_hyp_94 (h_lin_indep_hyp_94.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have polynomial_rings_eq_lem_496 : ⇑matrix_linear_eq_lem_4104 = w ∘ (a ∘ eqv) := Basis.coe_mk _ _
  have : Nonempty (Fin (finrank F V) → ι) := ⟨a ∘ eqv⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Finite.exists_max fun K : Fin (finrank F V) → ι => v (matrix_linear_eq_lem_4104.det (w ∘ K))
  have h1 : matrix_linear_eq_lem_4104.det (w ∘ (a ∘ eqv)) = 1 := by rw [← polynomial_rings_eq_lem_496]; exact matrix_linear_eq_lem_4104.det_self
  have coeff_ne_zero_of_val_lem : matrix_linear_eq_lem_4104.det (w ∘ J) ≠ 0 := by
    intro h
    have := matrix_eq_zero_lem_168 (a ∘ eqv)
    simp [h1, h] at this
  obtain ⟨h_step_hyp_13592, h_step_hyp_51918⟩ := (Module.Basis.is_basis_iff_det matrix_linear_eq_lem_4104).2 (isUnit_iff_ne_zero.2 coeff_ne_zero_of_val_lem)
  refine ⟨J, h_step_hyp_13592, fun i => ⟨fun k => (Basis.mk h_step_hyp_13592 h_step_hyp_51918.ge).coord k (w i), fun k => ?_, ?_⟩⟩
  · have hk := LinearMap.congr_fun (matrix_linear_eq_lem_4104.det_smul_mk_coord_eq_det_update h_step_hyp_13592 h_step_hyp_51918.ge k) (w i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply] at hk
    have hc : (Basis.mk h_step_hyp_13592 h_step_hyp_51918.ge).coord k (w i) =
        matrix_linear_eq_lem_4104.det (w ∘ Function.update J k i) * (matrix_linear_eq_lem_4104.det (w ∘ J))⁻¹ := by
      rw [Function.comp_update, eq_mul_inv_iff_mul_eq₀ coeff_ne_zero_of_val_lem, mul_comm]
      exact hk
    have core_arithmetic_eq_lem_15176 : v (matrix_linear_eq_lem_4104.det (w ∘ J)) ≠ 0 := (Valuation.ne_zero_iff v).2 coeff_ne_zero_of_val_lem
    dsimp only
    rw [hc, map_mul, map_inv₀]
    calc v (matrix_linear_eq_lem_4104.det (w ∘ Function.update J k i)) * (v (matrix_linear_eq_lem_4104.det (w ∘ J)))⁻¹
        ≤ v (matrix_linear_eq_lem_4104.det (w ∘ J)) * (v (matrix_linear_eq_lem_4104.det (w ∘ J)))⁻¹ := by
          gcongr
          exact matrix_eq_zero_lem_168 _
      _ = 1 := mul_inv_cancel₀ core_arithmetic_eq_lem_15176
  · conv_lhs => rw [← (Basis.mk h_step_hyp_13592 h_step_hyp_51918.ge).sum_repr (w i)]
    simp [Basis.coord_apply]

theorem finrank_submodule_le_of_lin_indep_lem_2 {E ι : Type} [AddCommGroup E] [Module F E] [Finite ι] (m : ι → E) :
    ∃ J : Fin (finrank F (Submodule.span F (Set.range m))) → ι, LinearIndependent F (m ∘ J) ∧
      ∀ i, ∃ c : Fin (finrank F (Submodule.span F (Set.range m))) → F,
        (∀ a, v (c a) ≤ 1) ∧ m i = ∑ a, c a • m (J a) := by
  set U := Submodule.span F (Set.range m)
  have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range m)
  let m' : ι → U := fun i => ⟨m i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hm' : Submodule.span F (Set.range m') = ⊤ := by
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  obtain ⟨J, hli, hc⟩ := sum_le_of_finrank_lin_indep_lem_4 v m' hm' _ rfl
  refine ⟨J, hli.map' U.subtype (Submodule.ker_subtype U), fun i => ?_⟩
  obtain ⟨c, hc1, norm_le_lem_26⟩ := hc i
  refine ⟨c, hc1, ?_⟩
  have := congrArg Subtype.val norm_le_lem_26
  simpa [m'] using this

theorem finrank_submodule_le_of_lin_indep_lem {E ι : Type} [AddCommGroup E] [Module F E] [Fintype ι] (m : ι → E) :
    ∃ J : Fin (finrank F (Submodule.span F (Set.range m))) → ι, LinearIndependent F (m ∘ J) ∧
      ∀ b : ι → F, (∀ i, v (b i) ≤ 1) → ∃ c : Fin (finrank F (Submodule.span F (Set.range m))) → F,
        (∀ a, v (c a) ≤ 1) ∧ ∑ i, b i • m i = ∑ a, c a • m (J a) := by
  obtain ⟨J, hli, hc⟩ := finrank_submodule_le_of_lin_indep_lem_2 v m
  choose c hc1 norm_le_lem_26 using hc
  refine ⟨J, hli, fun b hb => ⟨fun a => ∑ i, b i * c i a, fun a => ?_, ?_⟩⟩
  · refine v.map_sum_le fun i _ => ?_
    rw [map_mul]
    exact mul_le_one' (hb i) (hc1 i a)
  · conv_lhs => enter [2, i]; rw [norm_le_lem_26 i]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

open Classical in
theorem finrank_exists_of_submodule_lem_14 {ι : Type} [Finite ι] (E : Submodule F (ι → F)) :
    ∃ (e : Basis (Fin (finrank F E)) F E) (J : Fin (finrank F E) → ι),
      (∀ a b, (e a : ι → F) (J b) = if a = b then 1 else 0) ∧ ∀ a i, v ((e a : ι → F) i) ≤ 1 := by
  let m : ι → Module.Dual F E := fun i => (LinearMap.proj i : (ι → F) →ₗ[F] F).comp E.subtype
  have hm : Submodule.span F (Set.range m) = ⊤ := by
    have matrix_linear_eq_lem_10524 : (Submodule.span F (Set.range m)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      rw [Submodule.mem_bot]
      ext i
      simpa [m] using hx (m i) (Submodule.subset_span (Set.mem_range_self i))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span F (Set.range m)), matrix_linear_eq_lem_10524,
      Submodule.dualAnnihilator_bot]
  obtain ⟨J, hli, hc⟩ :=
    sum_le_of_finrank_lin_indep_lem_4 v m hm _ (Subspace.dual_finrank_eq (K := F) (V := E))
  let f : Basis (Fin (finrank F E)) F (Module.Dual F E) :=
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp [Subspace.dual_finrank_eq])).ge
  let e : Basis (Fin (finrank F E)) F E := f.dualBasis.map (Module.evalEquiv F E).symm
  have key : ∀ a (φ : Module.Dual F E), φ (e a) = f.dualBasis a φ := by
    intro a φ
    have := LinearEquiv.apply_symm_apply (Module.evalEquiv F E) (f.dualBasis a)
    rw [← this]
    simp [e]
  have matrix_eq_zero_lem_168 : ∀ a b, (e a : ι → F) (J b) = if b = a then 1 else 0 := by
    intro a b
    change m (J b) (e a) = _
    rw [key, ← f.dualBasis_apply_self]
    simp [f]
  refine ⟨e, J, fun a b => ?_, fun a i => ?_⟩
  · rw [matrix_eq_zero_lem_168]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · obtain ⟨c, hc1, norm_le_lem_26⟩ := hc i
    have : (e a : ι → F) i = c a := by
      change m i (e a) = _
      rw [norm_le_lem_26]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [show ∀ b, m (J b) (e a) = if b = a then 1 else 0 from fun b => matrix_eq_zero_lem_168 a b]
      simp
    rw [this]
    exact hc1 a

end Arithmetic2.CurveReduction
