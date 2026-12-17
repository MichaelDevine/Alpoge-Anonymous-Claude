module
public import Proofs.Complex.SubringComplexFinset3
public import Proofs.MvPolynomial.MvpolyComplexFinsetEq5
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem aux_lem_20579 (h : polyIdealAlgHomDef_3) : mvpolyPolyRingHomDef := by
  intro A ι _ _ n N f hn aux_sym_4200 hinv
  classical
  let S := subringComplexDef_6 A hn
  have aux_sym_3593 : ∀ a, f a ∈ S := fun a => by
    obtain ⟨β, hβ, he⟩ := aux_sym_4200 a
    exact of_subring_complex_lem_10 hβ he
  let E := Finset.univ.filter fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a
  let Q : MvPolynomial (Option ι) S := ∏ e ∈ E, (MvPolynomial.X none -
    ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a), aux_sym_3593 (e a)⟩ : S))
  let ev : ℍ → (S →+* ℂ) := fun τ => (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp S.subtype
  have hQ : ∀ τ, MvPolynomial.map (ev τ) Q = ∏ e ∈ E, (MvPolynomial.X none -
      ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) := by
    intro τ
    simp only [Q, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hcoeff : ∀ m τ, ((Q.coeff m : S) : ℍ → ℂ) τ = (MvPolynomial.map (ev τ) Q).coeff m := by
    intro m τ
    rw [MvPolynomial.coeff_map]
    rfl
  have h_step_46863 : ∀ m (g : SL(2, ℤ)) τ, ((Q.coeff m : S) : ℍ → ℂ) (g • τ) =
      ((Q.coeff m : S) : ℍ → ℂ) τ := by
    intro m g τ
    rw [hcoeff, hcoeff, hQ, hQ]
    exact congrArg (fun R => R.coeff m) (mvpoly_finset_eq_of_complex_lem f hinv g τ)
  have hP : ∀ m, ∃ P : Polynomial A, ∀ τ,
      ((Q.coeff m : S) : ℍ → ℂ) τ = Polynomial.eval₂ A.subtype (aux_sym_10519 τ) P := by
    intro m
    obtain ⟨K, β, hβ, hs⟩ := (Q.coeff m).2
    obtain ⟨P, -, -, h_step_14665⟩ := h A ⊤ n K (fun k => ⟨β k, hβ k⟩) _ hn (h_step_46863 m)
      (fun _ => Submodule.mem_top) hs
    exact ⟨P, fun τ => (h_step_14665 τ).trans (Polynomial.aeval_def _ _)⟩
  choose P hP using hP
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (P m), fun τ => ?_⟩
  rw [← hQ τ]
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hm
  · exact hP m τ
  · rw [not_not] at hm
    rw [hm, map_zero, map_zero]

end AuxNs3019
