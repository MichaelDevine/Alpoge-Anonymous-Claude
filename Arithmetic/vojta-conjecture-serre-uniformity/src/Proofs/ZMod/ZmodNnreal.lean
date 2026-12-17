import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def zmodDef_233 (u c : ι → ZMod N) : (AuxStruct196 dep → ZMod N) →+ (AuxStruct196 dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.aux_sym_788.aux_sym_73 β) * v (β, true)
    | (β, true) => u (G.aux_sym_788.aux_sym_73 β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem surjective_of_zmod_lem (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (zmodDef_233 (dep := dep) u c) := by
  intro w
  let x : aux_sym_788 dep → ZMod N := fun β => ((hu (G.aux_sym_788.aux_sym_73 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.aux_sym_788.aux_sym_73 β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.aux_sym_788.aux_sym_73 β) * x β + c (G.aux_sym_788.aux_sym_73 β) * x β = w (β, false)
    ring
  · show u (G.aux_sym_788.aux_sym_73 β) * (((hu (G.aux_sym_788.aux_sym_73 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.aux_sym_788.aux_sym_73 β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem zmod_lem_158 (q : ℕ) (aux_sym_9930 : ι → ℕ) (z : ι → ℤ) (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) (ω : aux_sym_1797) :
    (fun α => aux_decl_774 q aux_sym_9930 z E α ω) =
      zmodDef_233 (fun l => (q : ZMod N) ^ aux_sym_9930 l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem aux_lem_26688 : auxDef_11592 := by
  intro _ ι _ _ dep N q _ aux_sym_9930 z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := surjective_of_zmod_lem (dep := dep) (fun l => (q : ZMod N) ^ aux_sym_9930 l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (aux_sym_1256.aux_lem_30302 _ hs)
    convert this using 1
    funext ω
    exact zmod_lem_158 q aux_sym_9930 z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.aux_sym_788.aux_sym_73 β) : ZMod N) * E (β, true) ω +
          y (G.aux_sym_788.aux_sym_73 β) * ((q : ZMod N) ^ aux_sym_9930 (G.aux_sym_788.aux_sym_73 β) * E (β, true) ω) =
        E (β, false) ω + (z (G.aux_sym_788.aux_sym_73 β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end aux_sym_5167.E.AuxStruct286
