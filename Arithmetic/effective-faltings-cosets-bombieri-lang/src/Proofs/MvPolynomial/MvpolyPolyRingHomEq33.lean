module
public import Proofs.NumberField.NumberFieldMvpolyRingHom14

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial

namespace AuxNs3036
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem aux_eq_lem_14593 (x : ι → S) : (aux_sym_3563 Empty.elim x).comp (aux_sym_9076 c) = aux_sym_3563 c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, aux_sym_9076, aux_sym_3563, aux_sym_3563, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem eq_of_mvpoly_lem_280 (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_3563 Empty.elim x (aux_sym_9076 c F) = aux_sym_3563 c x F :=
  DFunLike.congr_fun (aux_eq_lem_14593 c x) F

theorem eq_of_mvpoly_poly_lem_61 (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aux_sym_7206 Empty.elim x Θ (a.map (aux_sym_9076 c)) = aux_sym_7206 c x Θ a := by
  rw [aux_sym_7206, Polynomial.eval₂_map, aux_eq_lem_14593, aux_sym_7206]

theorem mvpoly_lem_25 (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (aux_sym_9076 c F) = aux_sym_9076 c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [aux_sym_9076, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (aux_sym_9076 c (X l)) = aux_sym_9076 c (pderiv (.inr o) (X l)) := by
      rw [aux_sym_9076, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end AuxNs3036
open AuxNs3036

theorem aux_lem_21227 : numberFieldDef_43 := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩, hdl, hW, h_step_16731, hP⟩
  refine ⟨fun h S _ T Θ v hu hw aux_sym_6589 => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold AuxNs400.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, eq_of_mvpoly_lem_280]) (by rwa [← hW, eq_of_mvpoly_poly_lem_61])
      fun f => by rw [← hdl, eq_of_mvpoly_lem_280, ← (h_step_16731 f).1, eq_of_mvpoly_poly_lem_61, aux_sym_6589]
    simpa only [← hW, Polynomial.derivative_map, eq_of_mvpoly_poly_lem_61, ← fun f => (h_step_16731 f).1, ← fun f => (h_step_16731 f).2, ← hP,
      mvpoly_lem_25, eq_of_mvpoly_lem_280, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← aux_sym_10106, ← h7, ← h_step_21241] using this
  · exact ⟨by rw [← hdl, eq_of_mvpoly_lem_280], by rw [← hW, Polynomial.map_map, aux_eq_lem_14593],
      fun f => by rw [← (h_step_16731 f).2, Polynomial.map_map, aux_eq_lem_14593]⟩
  · rw [AuxNs400.val, AuxNs400.val, ← hdl, eq_of_mvpoly_lem_280, ← (h_step_16731 f).1, eq_of_mvpoly_poly_lem_61]

end aux_sym_5167.aux_sym_10678.AuxNs6472
