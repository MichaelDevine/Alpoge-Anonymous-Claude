import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1408

variable {X : Type}

def aux_decl_429 (s : Set X) : Submodule ℂ (X → ℂ) where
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

def aux_decl_284 (s : Set X) : aux_decl_429 s ≃ₗ[ℂ] (s → ℂ) := by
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

theorem finrank_complex_eq_lem_8 (s : Set X) (hs : s.Finite) : Module.finrank ℂ (aux_decl_429 s) = s.ncard := by
  have := hs.fintype
  rw [(aux_decl_284 s).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

end AuxNs1408

theorem AuxNs1408 : AuxNs2620 := by
  intro _ X _ U φ hU
  have h_step_23817 : ∀ ξ, U.aux_sym_124 ξ = U.Ω := by
    intro ξ
    ext x
    simp only [aux_sym_2191.aux_sym_124, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hfin : U.Ω.Finite := by
    have := hU.2.2.2 0
    rwa [h_step_23817] at this
  have hadj : U.aux_decl_76 φ = (AuxNs1408.aux_decl_429 U.Ω : Set (X → ℂ)) := by
    ext f
    constructor
    · intro hf
      exact hf.2.1
    · intro hf
      refine ⟨?_, hf, ?_⟩
      · intro O σ _
        exact (differentiable_of_subsingleton (𝕜 := ℂ)).differentiableOn
      · unfold aux_sym_2191.aux_sym_127
        have hconst : ∀ ξ : AuxStruct22 0, (∑' x : U.aux_sym_124 ξ,
            ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
            ∑' x : U.aux_sym_124 0, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
          intro ξ
          rw [Subsingleton.elim ξ 0]
        simp_rw [hconst]
        rw [lintegral_const]
        refine ENNReal.mul_lt_top ?_ ?_
        · have : Fintype (U.aux_sym_124 0) := (hU.2.2.2 0).fintype
          rw [tsum_fintype]
          refine ENNReal.sum_lt_top.mpr fun x _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
          exact ENNReal.pow_lt_top enorm_lt_top
        · simp [MeasureTheory.volume_pi]
  have aux_sym_8921 : U.aux_sym_377 = U.Ω.ncard := by
    unfold aux_sym_2191.aux_sym_377
    simp_rw [h_step_23817]
    exact ciSup_const
  unfold dim
  rw [hadj, Submodule.span_eq, AuxNs1408.finrank_complex_eq_lem_8 _ hfin, aux_sym_8921]

end aux_sym_5167.aux_sym_7962.AuxNs20
