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
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma tensor_liouville_lt_lem_4 (h : S i) (h' : S j) (e : artinGaloisDef_56 S i = artinGaloisDef_56 S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → artinGaloisDef_56 S i < artinGaloisDef_56 S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
end

end
end CoreArithmeticNs3962
