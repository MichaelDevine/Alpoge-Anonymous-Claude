module
public import Proofs.PolynomialRings.ArtinGaloisNs2960Specialise

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial

namespace ArtinGaloisNs1330
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem mvpoly_poly_abs_eq_lem_66 (x : ι → S) : (mvpolyPolyDef_454 Empty.elim x).comp (specialise c) = mvpolyPolyDef_454 c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, specialise, mvpolyPolyDef_454, mvpolyPolyDef_454, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem mvpoly_poly_eq_lem_2506 (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDef_454 Empty.elim x (specialise c F) = mvpolyPolyDef_454 c x F :=
  DFunLike.congr_fun (mvpoly_poly_abs_eq_lem_66 c x) F

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1364 (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    zmodDef_250 Empty.elim x Θ (a.map (specialise c)) = zmodDef_250 c x Θ a := by
  rw [zmodDef_250, Polynomial.eval₂_map, mvpoly_poly_abs_eq_lem_66, zmodDef_250]

theorem mvpoly_poly_deriv_eq_lem_16 (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (specialise c F) = specialise c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [specialise, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (specialise c (X l)) = specialise c (pderiv (.inr o) (X l)) := by
      rw [specialise, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end ArtinGaloisNs1330
open ArtinGaloisNs1330

theorem polynomial_rings_eq_lem_4692 : PolynomialRingsStruct96 := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩, hdl, hW, h_le_hyp_4608, hP⟩
  refine ⟨fun h S _ T Θ v hu hw core_arithmetic_eq_lem_15176 => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold ArtinGaloisNs80.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, mvpoly_poly_eq_lem_2506]) (by rwa [← hW, polynomial_rings_eq_of_mvpoly_poly_lem_1364])
      fun f => by rw [← hdl, mvpoly_poly_eq_lem_2506, ← (h_le_hyp_4608 f).1, polynomial_rings_eq_of_mvpoly_poly_lem_1364, core_arithmetic_eq_lem_15176]
    simpa only [← hW, Polynomial.derivative_map, polynomial_rings_eq_of_mvpoly_poly_lem_1364, ← fun f => (h_le_hyp_4608 f).1, ← fun f => (h_le_hyp_4608 f).2, ← hP,
      mvpoly_poly_deriv_eq_lem_16, mvpoly_poly_eq_lem_2506, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← core_arithmetic_eq_lem_23628, ← h7, ← h_dvd_hyp_98] using this
  · exact ⟨by rw [← hdl, mvpoly_poly_eq_lem_2506], by rw [← hW, Polynomial.map_map, mvpoly_poly_abs_eq_lem_66],
      fun f => by rw [← (h_le_hyp_4608 f).2, Polynomial.map_map, mvpoly_poly_abs_eq_lem_66]⟩
  · rw [ArtinGaloisNs80.val, ArtinGaloisNs80.val, ← hdl, mvpoly_poly_eq_lem_2506, ← (h_le_hyp_4608 f).1, polynomial_rings_eq_of_mvpoly_poly_lem_1364]

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
