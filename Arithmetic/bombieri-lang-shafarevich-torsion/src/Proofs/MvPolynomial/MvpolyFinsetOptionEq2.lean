import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs5757

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem aux_eq_lem_10893 (hF : prodDef_80) (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r)
    (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R)
    (hden : aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 a) = aux_sym_636 c x a := by
  have hE : E * ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ aux_sym_203 g = 1 := by
    rw [aux_decl_360, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (auxDef_14162 s r φ) (fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)) (aux_sym_203 g) 0 E
    (aux_sym_636 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [aux_decl_9, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end AuxNs5757

open AuxNs5757 in
theorem aux_lem_8633 : AuxNs5757 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, aux_sym_3711.aux_sym_201, auxDef_7563, auxDef_11667, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (aux_eq_lem_10893 hF P 𝓛 c x E hden _).symm

end aux_sym_5167.AuxNs1036
