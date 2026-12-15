module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart47
public import Proofs.PolynomialRings.PolynomialRingsNs70PolynomialRingsEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart5

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs1128
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs2096

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_26 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (l : List σ) :
    Bounded2 (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := CombinatoricsGraphNs518.deriv_prop_of_mvpoly_poly_lem_30 ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end PolynomialRingsNs2096

open PolynomialRingsNs2096 in
theorem polynomial_rings_eq_lem_3600 : PolynomialRingsNs2096 := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, h_exp_le_hyp_114⟩ := Arithmetic2.V.EffectiveForm.PolynomialRingsNs70.core_arithmetic_prop_lem_2 Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, h_exp_le_hyp_114⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (deriv_tot_deg_le_of_mvpoly_poly_lem_26 hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (hH i)

end Corollaries.CoreArithmeticNs1128
