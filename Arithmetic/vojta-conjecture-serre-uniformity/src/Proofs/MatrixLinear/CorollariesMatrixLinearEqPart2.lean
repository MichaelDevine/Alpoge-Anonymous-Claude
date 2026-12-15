module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs3160Part2
public import Proofs.PolynomialRings.CorollariesMvpolyPolySum
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum

@[expose] public section

namespace Corollaries

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem matrix_linear_eq_lem_8756 (h : PolyIdealHasSumStruct2) : IsMvpolyPolySumExistsPred4 := by
  intro A ι _ _ n N f hn matrix_linear_eq_lem_5150 hinv
  classical
  let S := coreArithmeticDef_1392 A hn
  have artin_galois_exists_lem_314 : ∀ a, f a ∈ S := fun a => by
    obtain ⟨β, hβ, he⟩ := matrix_linear_eq_lem_5150 a
    exact core_arithmetic_prop_lem_3902 hβ he
  let E := Finset.univ.filter fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a
  let Q : MvPolynomial (Option ι) S := ∏ e ∈ E, (MvPolynomial.X none -
    ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a), artin_galois_exists_lem_314 (e a)⟩ : S))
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
  have h_cont_hyp_236 : ∀ m (g : SL(2, ℤ)) τ, ((Q.coeff m : S) : ℍ → ℂ) (g • τ) =
      ((Q.coeff m : S) : ℍ → ℂ) τ := by
    intro m g τ
    rw [hcoeff, hcoeff, hQ, hQ]
    exact congrArg (fun R => R.coeff m) (mvpoly_poly_sum_exists_lem_20 f hinv g τ)
  have hP : ∀ m, ∃ P : Polynomial A, ∀ τ,
      ((Q.coeff m : S) : ℍ → ℂ) τ = Polynomial.eval₂ A.subtype (discrMatrixDef τ) P := by
    intro m
    obtain ⟨K, β, hβ, hs⟩ := (Q.coeff m).2
    obtain ⟨P, -, -, h_mem_hyp_1184⟩ := h A ⊤ n K (fun k => ⟨β k, hβ k⟩) _ hn (h_cont_hyp_236 m)
      (fun _ => Submodule.mem_top) hs
    exact ⟨P, fun τ => (h_mem_hyp_1184 τ).trans (Polynomial.aeval_def _ _)⟩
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

end Corollaries
