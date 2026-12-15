module

public import Proofs.CoreArithmetic.ModularFormProd140
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology EisensteinSeries

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

theorem tendsto_norm_prop_lem_2 :
    Tendsto (fun τ : ℍ ↦ ‖discrDef_10 τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have val_fld_2138 : Tendsto (fun τ : ℍ ↦ ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
    simpa using ((hE.pow 3).norm)
  have hΔ : Tendsto (fun τ : ℍ ↦ discriminant τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ discriminant_isZeroAtImInfty
      (Eventually.of_forall discriminant_ne_zero)
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hΔ
  refine (val_fld_2138.pos_mul_atTop one_pos hinv).congr fun τ ↦ ?_
  simp [discrDef_10, div_eq_mul_inv]

theorem core_arithmetic_eq_lem_18012 : (Set.range discrDef_10).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨τ, hτ⟩ := (tendsto_norm_prop_lem_2.eventually_gt_atTop C).exists
  exact (hC _ ⟨τ, rfl⟩).not_gt hτ

theorem core_arithmetic_eq_lem_9590 {P Q : ℂ[X]}
    (h : ∀ τ : ℍ, P.eval (discrDef_10 τ) = Q.eval (discrDef_10 τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (core_arithmetic_eq_lem_18012.mono ?_))
  rintro _ ⟨τ, rfl⟩
  simp [IsRoot, h τ]

end CoreArithmeticNs1176
