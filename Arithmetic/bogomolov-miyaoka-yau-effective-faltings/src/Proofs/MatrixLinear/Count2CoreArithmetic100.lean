import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs528

variable {X : Type}

def coreArithmeticDef_100 (s : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ x ∉ s, f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    simp [hf x hx, hg x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c f hf x hx
    simp [hf x hx]

def wittSubspaceDef_24 (s : Set X) : coreArithmeticDef_100 s ≃ₗ[ℂ] (s → ℂ) := by
  classical
  exact
    { toFun := fun f x => f.1 x
      invFun := fun g => ⟨fun x => if h : x ∈ s then g ⟨x, h⟩ else 0, by
        intro x hx
        simp [hx]⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ s
        · simp [hx]
        · simp only [hx, dite_false]
          exact (f.2 x hx).symm
      right_inv := by
        intro g
        funext x
        simp }

theorem finrank_ncard_eq_lem_4 (s : Set X) (hs : s.Finite) : Module.finrank ℂ (coreArithmeticDef_100 s) = s.ncard := by
  have := hs.fintype
  rw [(wittSubspaceDef_24 s).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end MatrixLinearNs528

theorem MatrixLinearNs528 : AbelianHeightsNs224 := by
  intro _ X _ U φ hU
  have h_step_hyp_26934 : ∀ ξ, U.abs_le_lem_6 ξ = U.Ω := by
    intro ξ
    ext x
    simp only [MatrixLinearNs626.abs_le_lem_6, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hfin : U.Ω.Finite := by
    have := hU.2.2.2 0
    rwa [h_step_hyp_26934] at this
  have hadj : U.matrix_linear_eventually_lem_2 φ = (MatrixLinearNs528.coreArithmeticDef_100 U.Ω : Set (X → ℂ)) := by
    ext f
    constructor
    · intro hf
      exact hf.2.1
    · intro hf
      refine ⟨?_, hf, ?_⟩
      · intro O σ _
        exact (differentiable_of_subsingleton (𝕜 := ℂ)).differentiableOn
      · unfold MatrixLinearNs626.mass_2
        have hconst : ∀ ξ : Space2 0, (∑' x : U.abs_le_lem_6 ξ,
            ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
            ∑' x : U.abs_le_lem_6 0, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
          intro ξ
          rw [Subsingleton.elim ξ 0]
        simp_rw [hconst]
        rw [lintegral_const]
        refine ENNReal.mul_lt_top ?_ ?_
        · have : Fintype (U.abs_le_lem_6 0) := (hU.2.2.2 0).fintype
          rw [tsum_fintype]
          refine ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.pow_lt_top enorm_lt_top
        · simp [MeasureTheory.volume_pi]
  have IsPolyCoeffNatDegLePred6 : U.deg_ne_lem = U.Ω.ncard := by
    unfold MatrixLinearNs626.deg_ne_lem
    simp_rw [h_step_hyp_26934]
    exact ciSup_const
  unfold dim
  rw [hadj, Submodule.span_eq, MatrixLinearNs528.finrank_ncard_eq_lem_4 _ hfin, IsPolyCoeffNatDegLePred6]

end Arithmetic2.MilnorWood.Count2
