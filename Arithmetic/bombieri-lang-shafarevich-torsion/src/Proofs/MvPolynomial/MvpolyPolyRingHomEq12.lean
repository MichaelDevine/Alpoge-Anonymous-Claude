import Proofs.NumberField.NumberFieldMvpolyPoly25
import Proofs.WittVector.WittMvpolyPolyEq14
import Proofs.MvPolynomial.MvpolyPolyRingHomEq4

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open MvPolynomial aux_sym_5167.AuxNs477

namespace AuxNs3971

theorem eval_eq_of_mvpoly_ring_hom_lem_16 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end AuxNs3971

open AuxNs3971 in
theorem aux_lem_31804 : AuxNs3971 := by
  intro F _ _ p _ σ q G h_step_54303 u w hq hG hrel hg hΔ
  have aux_sym_398 : auxDef_426 (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_eq_of_mvpoly_ring_hom_lem_16 σ G
  have aux_sym_5060 : u.map σ * mvpolyPolyAevalDef_5 (map σ G) + w.map σ * Polynomial.derivative (mvpolyPolyAevalDef_5 (map σ G)) =
      Polynomial.C (σ h_step_54303) := by
    rw [AuxNs4395.eq_of_mvpoly_ring_hom_lem_37, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := aux_lem_3259 p q (map σ G) hq (hG.map σ) (aux_sym_398 ▸ hg) (σ h_step_54303) (u.map σ) (w.map σ) hΔ aux_sym_5060
  exact ⟨θ, hinj, by rw [hfac, aux_sym_398]; rfl⟩

end aux_sym_5167.aux_sym_10058.AuxNs781
