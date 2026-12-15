import Proofs.CombinatoricsGraph.MatrixLinearNs116InjDegStruct

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs1508

theorem submodule_exists_lem_84 {V : Type} [AddCommGroup V] [Module ℂ V] (N : Submodule ℂ V) {k : ℕ} (q : Fin k → V) :
    ∃ l : V →ₗ[ℂ] (Fin k → ℂ), ∀ v, (∃ t ∈ Submodule.span ℂ (range q), v - t ∈ N) → l v = 0 → v ∈ N := by
  let T : (Fin k → ℂ) →ₗ[ℂ] V ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination ℂ q
  obtain ⟨g₀, hg₀⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨g ∘ₗ N.mkQ, ?_⟩
  rintro v ⟨t, ht, core_arithmetic_eq_lem_15176⟩ hl
  rw [← Fintype.range_linearCombination] at ht
  obtain ⟨c, rfl⟩ := ht
  have hm : N.mkQ v ∈ LinearMap.range T := ⟨c, ((Submodule.Quotient.eq N).2 core_arithmetic_eq_lem_15176).symm⟩
  have h0 : g₀ ⟨_, hm⟩ = 0 := by rw [← hg]; exact hl
  have h1 := LinearMap.congr_fun hg₀ ⟨_, hm⟩
  rw [LinearMap.comp_apply, h0, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val h1).symm

theorem matrix_det_eq_lem_10 (n μ : ℕ) (ξ : Space2 n) : ∃ l : (Space2 n → ℂ) →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ g : Space2 n → ℂ, AnalyticAt ℂ g ξ → l g = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ‖g ζ‖ ≤ C * ‖ζ - ξ‖ ^ μ := by
  obtain ⟨q, hq⟩ := core_arithmetic_exists_lem_1138 n μ ξ
  let N : Submodule ℂ (Space2 n → ℂ) :=
    { carrier := {g | g =O[𝓝 ξ] fun ζ => ‖ζ - ξ‖ ^ μ}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := Asymptotics.isBigO_zero _ _
      smul_mem' := fun c _ hf => hf.const_smul_left c }
  obtain ⟨l, hl⟩ := submodule_exists_lem_84 N q
  refine ⟨l, fun g hg h0 => ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.IsBigO.bound (hl g (hq g hg) h0)
  exact ⟨C, hC.mono fun ζ hζ => by simpa using hζ⟩

end MatrixLinearNs1508

end Arithmetic2.MilnorWood.MatrixLinearNs116
