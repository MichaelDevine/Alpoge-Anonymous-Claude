import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790

open Filter Topology Module

private def matrixLinearDef_720 (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun := artinGaloisDef_98
  map_add' a b := by ext i; simp [artinGaloisDef_98]
  map_smul' c a := by ext i; simp [artinGaloisDef_98]

private theorem inj_eq_lem_436 (ι : Type) : Function.Injective (matrixLinearDef_720 ι) := by
  intro a b h
  funext i
  have := congrFun h i
  simpa [matrixLinearDef_720, artinGaloisDef_98] using this

private theorem norm_le_lem_580 {ι : Type} [Fintype ι] (a : ι → ℤ) (ha : a ≠ 0) : 1 ≤ ‖artinGaloisDef_98 a‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have h1 : (1 : ℝ) ≤ |(a i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  calc (1 : ℝ) ≤ ‖artinGaloisDef_98 a i‖ := by simpa [artinGaloisDef_98, Real.norm_eq_abs] using h1
    _ ≤ ‖artinGaloisDef_98 a‖ := norm_le_pi_norm (artinGaloisDef_98 a) i

private theorem submodule_eq_lem_364 (ι : Type) [Fintype ι] [DecidableEq ι] :
    Submodule.span ℝ (Set.range (artinGaloisDef_98 : (ι → ℤ) → ι → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  by_cases h : j = i
  · subst h; simp [artinGaloisDef_98]
  · simp [artinGaloisDef_98, h]

private theorem tendsto_mem_of_norm_lem {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [ProperSpace C] (Γ : AddSubgroup C) (h : ∀ r : ℝ, 0 < r → ∃ x ∈ Γ, x ≠ 0 ∧ ‖x‖ < r) :
    ∃ w : C, ‖w‖ = 1 ∧ ∀ t : ℝ, ∃ x : ℕ → C, (∀ k, x k ∈ Γ) ∧ Tendsto x atTop (𝓝 (t • w)) := by
  choose γ h_step_hyp_29922 h_le_hyp_8336 h_step_hyp_40360 using fun k : ℕ => h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hnorm : Tendsto (fun k => ‖γ k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => (h_step_hyp_40360 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ k, 0 < ‖γ k‖ := fun k => norm_pos_iff.mpr (h_le_hyp_8336 k)
  have hu : ∀ k, ‖γ k‖⁻¹ • γ k ∈ Metric.sphere (0 : C) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : C) 1).tendsto_subseq hu
  refine ⟨w, by simpa using hw, fun t => ?_⟩
  refine ⟨fun k => ⌊t / ‖γ (φ k)‖⌋ • γ (φ k), fun k => Γ.zsmul_mem (h_step_hyp_29922 _) _, ?_⟩
  have hr : Tendsto (fun k => ‖γ (φ k)‖) atTop (𝓝 0) := hnorm.comp hφ.tendsto_atTop
  have hfl : Tendsto (fun k => (⌊t / ‖γ (φ k)‖⌋ : ℝ) * ‖γ (φ k)‖) atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hr
    have hp := hpos (φ k)
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (t / ‖γ (φ k)‖))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / ‖γ (φ k)‖))
    rw [add_mul, one_mul] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (hfl.smul hlim).congr (fun k => ?_)
  rw [Function.comp_apply]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos (φ k)).ne', mul_one, Int.cast_smul_eq_zsmul]

theorem convex_measure_eq_zero_lem_822 : MatrixLinearNs224 := by
  intro ι _ _ U L N hN hL
  classical
  obtain ⟨C, h_det_ne_zero_hyp_60⟩ := Submodule.exists_isCompl U
  set π : (ι → ℝ) →ₗ[ℝ] C := Submodule.projectionOnto C U h_det_ne_zero_hyp_60.symm with hπ
  set g : (ι → ℤ) →ₗ[ℤ] C := (π.restrictScalars ℤ).comp (matrixLinearDef_720 ι) with h_step_hyp_50890
  have hg : ∀ a, g a = π (artinGaloisDef_98 a) := fun a => rfl
  have det_exists_lem_30 : ∀ a, g a = 0 ↔ artinGaloisDef_98 a ∈ U := fun a => by
    rw [hg, hπ, Submodule.projectionOnto_apply_eq_zero_iff]
  have key : ∀ a, ((g a : C) : ι → ℝ) = -(Submodule.projectionOnto U C h_det_ne_zero_hyp_60 (artinGaloisDef_98 a) : ι → ℝ) + artinGaloisDef_98 a := by
    intro a
    rw [hg, eq_neg_add_iff_add_eq]
    have h := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id h_det_ne_zero_hyp_60) (artinGaloisDef_98 a)
    simpa [hπ] using h
  by_cases hd : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ LinearMap.range g, x ≠ 0 → r ≤ ‖x‖
  · left
    obtain ⟨r, hr, h_step_hyp_7772⟩ := hd
    have h_mem_hyp_2074 : Submodule.span ℝ ((LinearMap.range g : Submodule ℤ C) : Set C) = ⊤ := by
      have h_closed_hyp_32 : ((LinearMap.range g : Submodule ℤ C) : Set C) = π '' Set.range artinGaloisDef_98 := by
        ext x
        simp only [LinearMap.coe_range, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨artinGaloisDef_98 a, ⟨a, rfl⟩, (hg a).symm⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, hg a⟩
      rw [h_closed_hyp_32, ← Submodule.map_span, submodule_eq_lem_364, Submodule.map_top, hπ,
        Submodule.range_projectionOnto]
    have : DiscreteTopology (LinearMap.range g) :=
      DiscreteTopology.of_forall_le_norm hr fun x hx =>
        h_step_hyp_7772 x x.2 (by simpa using hx)
    have : IsZLattice ℝ (LinearMap.range g) := ⟨h_mem_hyp_2074⟩
    have hrank : finrank ℤ (LinearMap.range g) = finrank ℝ C := ZLattice.rank ℝ _
    have h_step_hyp_34084 : finrank ℤ (LinearMap.range g) + finrank ℤ (LinearMap.ker g) = Fintype.card ι := by
      rw [← g.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
        Module.finrank_fintype_fun_eq_card]
    have hdim : finrank ℝ U + finrank ℝ C = Fintype.card ι := by
      rw [Submodule.finrank_add_eq_of_isCompl h_det_ne_zero_hyp_60, Module.finrank_fintype_fun_eq_card]
    have h_le_hyp_5810 : finrank ℤ (LinearMap.ker g) = finrank ℝ U := by omega
    set s : Set (ι → ℝ) := {x | x ∈ U ∧ ∃ a, x = artinGaloisDef_98 a} with hs
    have h_step_hyp_3824 : s = matrixLinearDef_720 ι '' (LinearMap.ker g : Set (ι → ℤ)) := by
      ext x
      simp only [hs, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, det_exists_lem_30]
      constructor
      · rintro ⟨hx, a, rfl⟩; exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a, rfl⟩
    have h_submodule_hyp_52 : Submodule.span ℤ s = (LinearMap.ker g).map (matrixLinearDef_720 ι) := by
      rw [h_step_hyp_3824, ← Submodule.map_span, Submodule.span_eq]
    have hdisc : DiscreteTopology (Submodule.span ℤ s) := by
      refine DiscreteTopology.of_forall_le_norm one_pos fun x hx => ?_
      have hx' : (x : ι → ℝ) ∈ (LinearMap.ker g).map (matrixLinearDef_720 ι) := h_submodule_hyp_52 ▸ x.2
      obtain ⟨a, -, ha⟩ := hx'
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hx
        ext1
        simpa using ha.symm
      calc (1 : ℝ) ≤ ‖artinGaloisDef_98 a‖ := norm_le_lem_580 a ha0
        _ = ‖x‖ := by rw [show artinGaloisDef_98 a = (x : ι → ℝ) from ha]; rfl
    have h_eq_hyp_6764 := Real.finrank_eq_int_finrank_of_discrete hdisc
    have hint : Set.finrank ℤ s = finrank ℝ U := by
      rw [Set.finrank, h_submodule_hyp_52, ← h_le_hyp_5810]
      exact ((LinearMap.ker g).equivMapOfInjective _ (inj_eq_lem_436 ι)).finrank_eq.symm
    have hle : Submodule.span ℝ s ≤ U := Submodule.span_le.mpr fun x hx => hx.1
    have heq : Submodule.span ℝ s = U :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [← Set.finrank, h_eq_hyp_6764, hint])
    exact heq.ge
  · right
    push Not at hd
    have : ProperSpace C := FiniteDimensional.proper_real C
    obtain ⟨w, hw1, hw⟩ := tendsto_mem_of_norm_lem (LinearMap.range g).toAddSubgroup hd
    refine ⟨(w : ι → ℝ), ?_, fun t => ?_⟩
    · intro h_mem_hyp_2694
      have hmem : (w : ι → ℝ) ∈ U ⊓ C := ⟨h_mem_hyp_2694, w.2⟩
      rw [h_det_ne_zero_hyp_60.inf_eq_bot, Submodule.mem_bot] at hmem
      have : w = 0 := Subtype.ext hmem
      simp [this] at hw1
    · obtain ⟨x, h_step_hyp_49636, hx⟩ := hw (t / N)
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hlim : Tendsto (fun k => ((N • x k : C) : ι → ℝ)) atTop (𝓝 (t • (w : ι → ℝ))) := by
        have h1 := (continuous_subtype_val.tendsto _).comp (hx.const_smul (N : ℝ))
        convert h1 using 1
        · funext k
          simp [Nat.cast_smul_eq_nsmul]
        · simp [smul_smul, mul_div_cancel₀ t hN']
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      obtain ⟨a, ha⟩ := h_step_hyp_49636 k
      refine ⟨_, neg_mem (Submodule.projectionOnto U C h_det_ne_zero_hyp_60 (artinGaloisDef_98 (N • a))).2, N • a, hL a, ?_⟩
      rw [← key, ← ha, map_nsmul]

end MatrixLinearNs790
