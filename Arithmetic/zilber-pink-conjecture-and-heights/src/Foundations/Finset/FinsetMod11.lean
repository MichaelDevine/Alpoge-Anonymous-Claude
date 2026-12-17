module
public import Foundations.Finset.FinsetMod6

@[expose] public section

namespace aux_sym_10863
open Finset aux_sym_6343 aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def aux_sym_332 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma aux_lt_lem_1161 (h : S j) : aux_sym_332 S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma aux_sym_2180 (h : S i) (h' : S j) (e : aux_sym_332 S i = aux_sym_332 S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → aux_sym_332 S a < aux_sym_332 S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne aux_sym_8036) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end aux_sym_10863
