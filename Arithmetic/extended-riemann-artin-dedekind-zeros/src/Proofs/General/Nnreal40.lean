module

public import Proofs.Measure.MeasureZmodExp8

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.NnrealNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem aux_lem_2041 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] (ξ : AuxStruct302 w (Box Q)) (y : AuxStruct302 w (Box q)) : Le zmodDef_292 ξ y 0 := by
  have hs : ∀ a b : Box Q, a = b := fun a b => funext fun α => isEmptyElim α
  refine ⟨fun d => ⟨fun a b _ => hs a b, fun a => ⟨a, hs _ _⟩⟩, fun A X _ => ?_⟩
  have hA : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => hs _ _
  rw [hA, dist_self]

end aux_sym_10207.aux_sym_5838.NnrealNs2
