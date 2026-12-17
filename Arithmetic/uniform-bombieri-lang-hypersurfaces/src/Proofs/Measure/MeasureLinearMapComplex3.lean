import Proofs.Convex.ConvexMeasureMvpolyEq
import Proofs.Measure.MeasureSubmoduleLinearMapEqZero2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_lem_1154 : auxDef_5235 := by
  intro aux_sym_3546 sh n μ X _ U A ξ hU hξ hA
  obtain ⟨r, hr, σ, -, hσ, hbij⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
  obtain ⟨l, hl⟩ := AuxNs3744.complex_lem_8 n μ ξ
  refine ⟨LinearMap.pi fun k => LinearMap.proj (finProdFinEquiv.symm k).2 ∘ₗ l ∘ₗ
    LinearMap.funLeft ℂ ℂ (σ (finProdFinEquiv.symm k).1) ∘ₗ A.subtype, fun f hf => ?_⟩
  have h (i : Fin U.aux_sym_377) : ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ‖f.1 (σ i ζ)‖ ≤ C * ‖ζ - ξ‖ ^ μ := by
    refine hl (f.1 ∘ σ i) (((aux_sym_3546.aux_sym_4241 n _ isOpen_ball).1 _ (hA f.1 f.2 _ _ (hσ i))).1 ξ (mem_ball_self hr))
      (funext fun j => ?_)
    have := congrFun hf (finProdFinEquiv (i, j))
    rw [LinearMap.pi_apply, Equiv.symm_apply_apply] at this
    exact this
  choose C hC using h
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 hC, ball_mem_nhds ξ hr] with ζ hζ hb x hx
  obtain ⟨i, -, rfl⟩ := (hbij ζ hb).surjOn hx
  exact (hζ i).trans (mul_le_mul_of_nonneg_right (hB ⟨i, rfl⟩) (by positivity))

end aux_sym_5167.aux_sym_7962.AuxNs362
