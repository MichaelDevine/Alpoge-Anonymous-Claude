module
public import Foundations.TensorSpectrum.CoreArithmeticNs3962ModuleUnit

@[expose] public section

namespace CoreArithmeticNs3962
open Finset TensorSpectrum CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def artinGaloisDef_56 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma abs_lt_lem_484 (h : S j) : artinGaloisDef_56 S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma tensor_liouville_lt_lem_4 (h : S i) (h' : S j) (e : artinGaloisDef_56 S i = artinGaloisDef_56 S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → artinGaloisDef_56 S a < artinGaloisDef_56 S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne coeff_ne_zero_of_val_lem) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end CoreArithmeticNs3962
