import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs3520

variable {σ : Type}

theorem aux_sym_6714 (hL : AuxNs3435) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem mvpoly_lem_226 (hL : AuxNs3435) (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem aux_lem_8754 (hL : AuxNs3435) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem aux_lem_9332 (hL : AuxNs3435) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_5406, -⟩ := hL σ σ g 0 P 0
  exact aux_sym_5406 hP k

theorem prod_of_mvpoly_lem_2 {τ : Type} (hL : AuxNs3435) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, aux_sym_388 1 (F i)) : aux_sym_388 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, aux_sym_2720, -⟩ := hL σ τ 1 1 0 0
  have h := (aux_sym_2720 t F hF).2
  rw [mul_one] at h
  exact aux_sym_6714 hL ht h

theorem aux_lem_33159 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end AuxNs3520

open AuxNs3520 in
theorem aux_lem_25403 : AuxNs3520 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : aux_sym_388 (s + r) (∏ l, aux_sym_271 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    prod_of_mvpoly_lem_2 hL Finset.univ _ (by simp) fun l _ => mvpoly_lem_226 hL _
  have hd : aux_sym_388 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, aux_sym_10066 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    prod_of_mvpoly_lem_2 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [aux_sym_10066, le_refl, ↓reduceIte]
      exact mvpoly_lem_226 hL _
  unfold prodDef_51
  exact aux_sym_6714 hL (aux_lem_33159 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (aux_lem_8754 hL (aux_lem_9332 hL hc D) (aux_lem_9332 hL hd _))

end aux_sym_5167.AuxNs1036
