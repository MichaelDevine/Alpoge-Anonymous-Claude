module
public import Proofs.ArtinGalois.PolynomialRingsNs1968MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

namespace PolynomialRingsNs874

theorem polynomial_rings_eq_of_mvpoly_poly_lem_174 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_136 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1294 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    mvpolyPolyMvpolyDef_112 T (fun i => map ψ (ρ i)) = map ψ (mvpolyPolyMvpolyDef_112 T ρ) := by
  unfold mvpolyPolyMvpolyDef_112
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end PolynomialRingsNs874

open PolynomialRingsNs874 in
theorem polynomial_rings_eq_lem_5280 : PolynomialRingsNs874 := by
  intro diff_det_eq_of_matrix_lem_6 h_step_hyp_8128 hlift K F π ι _ _ _ _ _ z p T ρ x hp h_mem_hyp_2968 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let h_step_hyp_45304 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have zmodDef_48 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, CoreArithmeticNs62.val, hp k]
  have mvpoly_poly_coeff_eq_lem_106 : (fun i => map z.φ (h_step_hyp_45304 i)) = fun i => PolynomialRingsNs14.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [h_step_hyp_45304, polynomial_rings_eq_of_mvpoly_poly_lem_136, zmodDef_48, PolynomialRingsNs14.subst]
  have h_poly_hyp_84 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (h_step_hyp_45304 i) = aeval x (PolynomialRingsNs14.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun mvpoly_poly_coeff_eq_lem_106 i, h_poly_hyp_84]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, h_step_hyp_45304 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have h_step_hyp_5298 : mvpolyPolyMvpolyDef_112 T h_step_hyp_45304 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← h_poly_hyp_84, ← polynomial_rings_eq_of_mvpoly_poly_lem_1294, mvpoly_poly_coeff_eq_lem_106] at h
    exact diff_det_eq_of_matrix_lem_6 ι F F T _ x het h
  obtain ⟨q, hq, h_ideal_hyp_104, h_norm_lt_hyp_88, h_step_hyp_43328⟩ := h_step_hyp_8128 ι z.A T h_step_hyp_45304 P hPprime hmem h_step_hyp_5298
  obtain ⟨K', _, _, x', z', hloc, hA, hx, witt_subspace_eq_zero_lem_174, hind, hadj⟩ := hlift K F ι z T x q hq h_mem_hyp_2968 h_ideal_hyp_104 h_step_hyp_43328
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := witt_subspace_eq_zero_lem_174 (h_step_hyp_45304 i) (h_norm_lt_hyp_88 i hi)
  rwa [polynomial_rings_eq_of_mvpoly_poly_lem_174] at h

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
