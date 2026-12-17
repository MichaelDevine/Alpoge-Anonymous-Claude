import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open Fintype (card)

namespace AuxNs2903

variable {σ : Type}

theorem aux_sym_6714 (hL : AuxNs3435) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem mvpoly_lem_83 (hL : AuxNs3435) (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem mvpoly_lem_226 (hL : AuxNs3435) (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem aux_sym_413 (hL : AuxNs3435) : aux_sym_388 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem mvpoly_lem_307 (hL : AuxNs3435) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem aux_sym_10023 {τ : Type} (hL : AuxNs3435) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem det_of_mvpoly_matrix_lem_9 (hL : AuxNs3435) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem aux_lem_31534 (hL : AuxNs3435) {s r : ℕ} {φ γ : Type} (P : aux_sym_3711 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    aux_sym_388 1 (P.aux_sym_288 (auxDef_10086 (γ := γ) (φ := φ)) j l k) := by
  unfold aux_sym_3711.aux_sym_288
  split_ifs
  · exact mvpoly_lem_226 hL _
  · exact aux_sym_413 hL
  · exact mvpoly_lem_83 hL 1

theorem aux_lem_9438 (hL : AuxNs3435) {s r : ℕ} {φ γ : Type} (P : aux_sym_3711 s r φ) (j : ℕ) :
    aux_sym_388 ((s + r) * (1 + (s + r))) (detDef_24 (γ := γ) (φ := φ) P j) :=
  det_of_mvpoly_matrix_lem_9 hL _ fun _ _ => aux_lem_31534 hL P j _ _

theorem aux_lem_25479 (hL : AuxNs3435) {s r g : ℕ} {φ : Type} (𝓛 : AuxNs455 (Fin s) r)
    (h : 𝓛.AuxNs32 g) : aux_sym_388 (r * (2 * g + r)) (auxDef_3176 (φ := φ) 𝓛) := by
  unfold auxDef_3176 aux_sym_343
  refine aux_sym_10023 hL (det_of_mvpoly_matrix_lem_9 hL _ fun i j => ?_) _
  exact mvpoly_lem_307 hL (aux_sym_10023 hL (h.2.2 i) _) _

end AuxNs2903

open AuxNs2903 in
theorem aux_lem_2481 : AuxNs2903 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact aux_sym_6714 hL h1 (mvpoly_lem_226 hL _)
  · exact aux_sym_6714 hL h1 (mvpoly_lem_226 hL _)
  · exact aux_sym_6714 hL h1 (by simpa [auxDef_3914, size] using mvpoly_lem_226 hL _)
  · refine aux_sym_6714 hL ?_ (aux_lem_9438 hL P j)
    nlinarith
  · refine aux_sym_6714 hL h1 ?_
    show aux_sym_388 1 (aux_sym_10066 _ _ _)
    simpa [aux_sym_10066] using mvpoly_lem_226 hL _
  · refine aux_sym_6714 hL ?_ (aux_lem_25479 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end aux_sym_5167.AuxNs1036
