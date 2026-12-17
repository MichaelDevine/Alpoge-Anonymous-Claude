import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open Fintype (card)

namespace AuxNs6830

theorem card_le_lem_163 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (auxDef_14162 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [auxDef_14162, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem aux_lem_6643 (hL : AuxNs3435) (hF : mvpolyCardProdDef) (hU : AuxNs2903)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : aux_sym_3711 s r φ} {𝓛 : AuxNs455 (Fin s) r}
    (hP : cardDef_60 D W T θ e t g P 𝓛) (k : auxDef_14162 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : aux_sym_388 b a) : aux_sym_388 (b + 9 * (g + 2) ^ 7) (aux_decl_9 P 𝓛 g k a) := by
  have hc : card (auxDef_14162 s r φ) ≤ (g + 2) ^ 3 :=
    card_le_lem_163 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (auxDef_3914 P 𝓛) a (aux_sym_203 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (auxDef_14162 s r φ) * (aux_sym_203 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (aux_sym_203 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_step_33036 : (g + 2) ^ 3 * (aux_sym_203 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [aux_sym_203]; ring
  omega

theorem aux_le_lem_8701 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end AuxNs6830

open AuxNs6830 in
theorem aux_lem_21479 : AuxNs6830 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_42554 := aux_le_lem_8701 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : aux_sym_388 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ aux_sym_758 s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := aux_lem_6643 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : aux_decl_9 P 𝓛 g (fun _ => 0) 1 = aux_decl_360 P 𝓛 g := by
      simp [aux_decl_9, aux_decl_360]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := aux_lem_6643 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end aux_sym_5167.AuxNs1036
