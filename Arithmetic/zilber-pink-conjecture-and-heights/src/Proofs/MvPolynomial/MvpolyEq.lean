import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

namespace AuxNs5364

theorem aux_lem_30641 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    aux_sym_4519 j (a * b) = aux_sym_4519 j a * aux_sym_4519 j b := by
  unfold aux_sym_4519
  exact map_mul _ a b

theorem of_mvpoly_lem_342 {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    aux_sym_4519 j a ∣ aux_sym_4519 j b := by
  unfold aux_sym_4519
  exact map_dvd _ h

theorem of_mvpoly_lem_361 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (aux_sym_4519 j a) := by
  unfold aux_sym_4519
  exact h.map _

end AuxNs5364

open AuxNs5364 in
theorem aux_lem_21898 : AuxNs5364 := by
  intro hA K _ j G hG x hx
  have hinv : aux_sym_4519 j (aux_sym_4519 (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_step_14939 : aux_sym_4519 (-j) (aux_sym_4519 j G) = G := (hA K j G).2.2.2.2
  have hd : aux_sym_4519 (-j) x * aux_sym_4519 (-j) x ∣ G := by
    rw [← aux_lem_30641, ← h_step_14939]
    exact of_mvpoly_lem_342 (-j) hx
  rw [← hinv]
  exact of_mvpoly_lem_361 j (hG _ hd)

end aux_sym_5167.AuxNs477
