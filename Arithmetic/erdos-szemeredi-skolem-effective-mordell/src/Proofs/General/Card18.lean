import Proofs.NumberField.NumberFieldPlaceFinrankLe4
import Proofs.NumberField.NumberFieldPlaceFinrankLe34

namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_309
open Fintype (card)

theorem aux_lem_4137 : AuxNs4001 := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg h_step_21196
  obtain ⟨⟨hmono, aux_sym_5406⟩, aux_sym_6565⟩ := hGG'
  have aux_sym_6294 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (aux_sym_5406 b)
  have aux_sym_8526 : id ≤ G := fun b => (Nat.le_add_right b 2).trans (aux_sym_6294 b)
  have h_step_47354 : g + 2 ≤ G g := aux_sym_6294 g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := aux_sym_5406 (G g)
    nlinarith
  have h_step_41074 : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := aux_sym_5406 _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le aux_sym_8526 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := aux_sym_6565 g
  have aux_sym_4448 : d ≤ g := by omega
  have h_step_24178 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast h_step_47354
  refine ⟨(5 * G g) ^ 5, h_step_41074, number_field_place_ne_zero_of_card_lem aux_lem_23513 hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast aux_sym_4448
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono aux_sym_4448
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end aux_sym_5167.V.aux_sym_7037.AuxNs207
