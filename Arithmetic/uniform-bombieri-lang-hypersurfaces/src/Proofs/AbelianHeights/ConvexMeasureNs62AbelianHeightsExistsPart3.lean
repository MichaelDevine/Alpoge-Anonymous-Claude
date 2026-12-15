module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEq
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsNe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart38
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNe
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem abelian_heights_exists_lem_146 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b)) :
    ∃ X', CoreArithmeticNs3616 X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have h_ne_zero_hyp_1696 := matrix_linear_ne_zero_lem_400 hX
  have hβ := matrix_linear_mem_lem_2306 hX
  obtain ⟨h_step_hyp_34934, matrix_deriv_coeff_eq_lem, h_step_hyp_22346, hca, h_mem_hyp_1682⟩ := abelian_heights_iff_lem_40 f hΔ a
  obtain ⟨h_step_hyp_6068, IsCoreArithmeticLtPred24, h_eq_hyp_6316, hcb, h_step_hyp_34204⟩ := abelian_heights_iff_lem_40 f hΔ b
  have h_step_hyp_53342 : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : IsIdealValProdExistsPred (W.map a) (W.map b) f.ι (IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem) := by
    refine ⟨h_step_hyp_34934, h_step_hyp_6068, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (h_mem_hyp_1682 z).1 hz
    refine (h_step_hyp_34204 _).2 ⟨detMatrixDef_4 X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_702 f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    abelian_heights_ne_zero_lem_386 zeta_lseries_eq_lem_36 deriv_eq_lem_500 L (W.map a) (W.map b) f.ι _ σ
      (h_step_hyp_53342 a) (h_step_hyp_53342 b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, h_step_hyp_27026, hc₁, h_mem_hyp_4242⟩ := abelian_heights_iff_lem_40 f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, h_step_hyp_48482, hc₂, h_mem_hyp_4182⟩ := abelian_heights_iff_lem_40 f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    abelian_heights_eq_lem_48 (hM₁.1.trans h_step_hyp_27026.1.symm) (hM₁.2.trans h_step_hyp_27026.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    abelian_heights_eq_lem_48 (hM₂.1.trans h_step_hyp_48482.1.symm) (hM₂.2.trans h_step_hyp_48482.2.symm)
  set α := σ (IsCoreArithmeticLtPred24 * detMatrixDef_4 X (f.τ a) / matrix_deriv_coeff_eq_lem)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb h_ne_zero_hyp_1696) hca)
  have hγ : α * c₁ / c₂ ∈ convexMeasureDef_76 (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp a)))
      (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (h_mem_hyp_4242 _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', h_step_hyp_25444, heq⟩ := (h_mem_hyp_4182 _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := matrix_linear_exists_lem_540 hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end Corollaries.ConvexMeasureNs62
