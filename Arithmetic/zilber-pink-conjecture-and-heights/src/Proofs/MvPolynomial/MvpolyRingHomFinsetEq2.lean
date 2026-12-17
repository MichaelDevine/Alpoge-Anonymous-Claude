module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix15

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

namespace AuxNs2692

theorem aeval_eval_eq_of_mvpoly_lem_9 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem aeval_of_mvpoly_ring_hom_lem_2 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem eq_of_mvpoly_ring_hom_lem_58 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvpolyMatrixDetDef_9 T (fun i => map ψ (ρ i)) = map ψ (mvpolyMatrixDetDef_9 T ρ) := by
  unfold mvpolyMatrixDetDef_9
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end AuxNs2692

open AuxNs2692 in
theorem aux_lem_23686 : AuxNs2692 := by
  intro aux_sym_6395 h_step_7145 hlift K F π ι _ _ _ _ _ z p T ρ x hp h_step_38448 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let h_step_39995 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have aux_sym_1515 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, AuxStruct13.val, hp k]
  have aux_sym_5060 : (fun i => map z.φ (h_step_39995 i)) = fun i => AuxNs47.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [h_step_39995, aeval_of_mvpoly_ring_hom_lem_2, aux_sym_1515, AuxNs47.subst]
  have h_step_47145 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (h_step_39995 i) = aeval x (AuxNs47.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun aux_sym_5060 i, h_step_47145]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, h_step_39995 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have h_step_4656 : mvpolyMatrixDetDef_9 T h_step_39995 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← h_step_47145, ← eq_of_mvpoly_ring_hom_lem_58, aux_sym_5060] at h
    exact aux_sym_6395 ι F F T _ x het h
  obtain ⟨q, hq, h_step_38416, h_step_47419, h_step_38262⟩ := h_step_7145 ι z.A T h_step_39995 P hPprime hmem h_step_4656
  obtain ⟨K', _, _, x', z', hloc, hA, hx, aux_sym_6647, hind, hadj⟩ := hlift K F ι z T x q hq h_step_38448 h_step_38416 h_step_38262
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := aux_sym_6647 (h_step_39995 i) (h_step_47419 i hi)
  rwa [aeval_eval_eq_of_mvpoly_lem_9] at h

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
