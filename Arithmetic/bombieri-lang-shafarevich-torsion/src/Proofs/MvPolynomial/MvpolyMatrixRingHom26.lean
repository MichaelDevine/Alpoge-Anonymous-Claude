module
public import Proofs.MvPolynomial.Mvpoly6
public import Proofs.MvPolynomial.MvpolySubmoduleIdealNeZero
public import Proofs.MvPolynomial.MvpolyIdealRingHom17
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

namespace AuxNs695

def aux_sym_5295 {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem sum_eq_of_mvpoly_lem_7 (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (aux_sym_5295 F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, aux_sym_5295,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem eq_of_mvpoly_ring_hom_lem_30 (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (aux_sym_5295 F H D).map f = aux_sym_5295 (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [aux_sym_5295, apply_ite f]

end AuxNs695

open AuxNs695 in
theorem aux_sym_3840 : auxDef_441 := by
  intro G G' hGG' aux_sym_8385 hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have h_step_48755 : aux_sym_8606 G := hGG'.1
  have h_step_23509 : auxDef_46 G := aux_sym_8385.2.2.1
  obtain ⟨h, hh, h_step_6897⟩ := hrel E g ι w hw
  have aux_sym_6589 : E.AuxStruct302 (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, aux_sym_6714 (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, aux_sym_6714 (by omega) hPb, hPz⟩
  obtain ⟨F, hF, h_step_42471⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) aux_sym_6589
  obtain ⟨e, c, d, hq⟩ := mvpoly_sum_exists_of_ideal_lem w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) h_step_42471 h_step_6897 hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := h_step_48755.aux_sym_266 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have aux_sym_3668 : G (2 * g) ≤ G^[2] g := h_step_48755.aux_le_lem_6 h2g
  have hgm : 2 * g < G (2 * g) := h_step_48755.aux_sym_117 _
  have h_step_48931 : G g ≤ G (2 * g) := h_step_48755.1 (by omega)
  have h_step_18168 : 3 ≤ G^[2] g := le_trans (by norm_num) (h_step_48755.aux_le_lem_4309 g)
  have h_step_17517 : 5 ≤ G^[3] g := h_step_48755.up (le_trans (by norm_num) (h_step_48755.aux_le_lem_4309 g)) (by norm_num)
  have aux_sym_1236 : G (2 * g) ^ 3 ≤ G^[3] g := h_step_48755.aux_sym_32 aux_sym_3668 h_step_18168
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := h_step_48755.aux_sym_351 h_step_17517 aux_sym_1236
  have aux_sym_6163 : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := h_step_48755.aux_le_lem_6 hsize
  have h_step_8699 : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ h_step_8699
  have h_step_48252 : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := aux_sym_5295 F H fun t j => pderiv (Sum.inl t) (F j)
  have h_step_41736 : aux_sym_270 (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ h_step_48931
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact aux_sym_6714 (by omega) (aux_lem_8754 (mvpoly_lem_307 (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact aux_sym_6714 (g := G (2 * g) + G (2 * g)) (by omega) (aux_lem_8754 (hF l).2 (hF k).2)
        · exact mvpoly_lem_83 _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact aux_sym_6714 (g := G g) (by omega) (aux_sym_10023 _ (hh i).2)
        · exact mvpoly_lem_83 _
  have hb : ∀ j, aux_sym_388 (5 * G (2 * g) ^ 3) (F j) := fun j => aux_sym_6714 h_step_48252 (hF j).2
  have hex : ∃ x, A.map (aux_sym_1546 ℚ) *ᵥ x = aux_sym_1546 ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [eq_of_mvpoly_ring_hom_lem_30, sum_eq_of_mvpoly_lem_7, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, h_step_38419, h_step_26681, -, hx⟩ := h_step_23509 (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F h_step_41736 hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial h_step_38419 ((h_step_26681.trans aux_sym_6163).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le aux_sym_3668 (by norm_num))).trans hdvd
  refine of_mvpoly_ideal_lem_6 w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) h_step_42471 (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [sum_eq_of_mvpoly_lem_7, Pi.smul_apply] at this
  exact this.symm

end aux_sym_5167.AuxNs2876
