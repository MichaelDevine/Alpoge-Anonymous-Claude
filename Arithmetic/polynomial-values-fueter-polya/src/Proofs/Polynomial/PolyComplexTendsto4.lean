module

public import Proofs.PowerSeries.PowerSeriesComplexAnalytic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology EisensteinSeries

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem tendsto_filter_lem_18 :
    Tendsto (fun τ : ℍ ↦ ‖aux_sym_7873 τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have aux_sym_3652 : Tendsto (fun τ : ℍ ↦ ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
    simpa using ((hE.pow 3).norm)
  have hΔ : Tendsto (fun τ : ℍ ↦ discriminant τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ discriminant_isZeroAtImInfty
      (Eventually.of_forall discriminant_ne_zero)
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hΔ
  refine (aux_sym_3652.pos_mul_atTop one_pos hinv).congr fun τ ↦ ?_
  simp [aux_sym_7873, div_eq_mul_inv]

theorem aux_lem_23357 : (Set.range aux_sym_7873).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨τ, hτ⟩ := (tendsto_filter_lem_18.eventually_gt_atTop C).exists
  exact (hC _ ⟨τ, rfl⟩).not_gt hτ

theorem eq_of_poly_complex_lem_7 {P Q : ℂ[X]}
    (h : ∀ τ : ℍ, P.eval (aux_sym_7873 τ) = Q.eval (aux_sym_7873 τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (aux_lem_23357.mono ?_))
  rintro _ ⟨τ, rfl⟩
  simp [IsRoot, h τ]

end aux_sym_3002
