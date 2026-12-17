module
public import Proofs.Measure.MeasureGaloisNumberField336
public import Proofs.Measure.MeasureZmodFinset6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982

theorem aux_lem_2270 {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, aux_sym_1797 → aux_sym_8728 D (aux_sym_4014 γ)) (h : AuxNs2909 (fun o γ => X γ o)) : AuxNs2909 (fun o α => X (pos α) o) := by
  let f : (∀ γ, aux_sym_8728 D (aux_sym_4014 γ)) →+ (∀ α, aux_sym_8728 D (aux_sym_4014 (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => aux_sym_8728 D (aux_sym_4014 γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => aux_sym_8728 D (aux_sym_4014 γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => aux_sym_8728 D (aux_sym_4014 γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact AuxNs2909.comp h (aux_lem_30302 f hf)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6740
