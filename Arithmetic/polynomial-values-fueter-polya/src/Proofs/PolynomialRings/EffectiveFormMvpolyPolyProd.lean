module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open MvPolynomial

namespace PolynomialRingsNs10

namespace ConvexMeasureNs18

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506

variable {τ K : Type} [Field K] (y : τ → K)

def mvpolyPolyProdDef (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem polynomial_rings_eq_of_mvpoly_poly_lem_446 (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (mvpolyPolyProdDef y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyProdDef]
  | add p q hp hq => simp_all [mvpolyPolyProdDef]
  | mul_X p n hp => cases n <;> simp_all [mvpolyPolyProdDef]

theorem deriv_eq_of_mvpoly_poly_lem_198 (P : MvPolynomial (Option τ) ℤ) :
    mvpolyPolyProdDef y (pderiv none P) = (mvpolyPolyProdDef y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyProdDef]
  | add p q hp hq => simp_all [mvpolyPolyProdDef]
  | mul_X p n hp => cases n <;> simp_all [mvpolyPolyProdDef, Derivation.leibniz] <;> ring

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_10 {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ mvpolyPolySuppDef_48 ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [mvpolyPolySuppDef_48] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ i).trans ih.1, (deriv_tot_deg_le_of_mvpoly_poly_lem_8 _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem polynomial_rings_le_lem_1526 {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end ConvexMeasureNs18

theorem polynomial_rings_eq_lem_826 : IsArtinGaloisEqPred906 := by
  intro G G' hG E g x ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩
  set q := ConvexMeasureNs18.mvpolyPolyProdDef E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_ne_zero_hyp_280)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, ConvexMeasureNs18.polynomial_rings_eq_of_mvpoly_poly_lem_446]; exact h_step_hyp_45232
  set m := q.rootMultiplicity x with h_step_hyp_22828
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos polynomial_rings_eq_lem_1442).mpr witt_subspace_prop_of_mvpoly_poly_lem_138
  have coeff_ne_zero_of_val_lem : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_step_hyp_22828, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x polynomial_rings_eq_lem_1442)
  have ideal_iff_lem_88 : m ≤ g := by
    have IsPolyCoeffNatDegLePred6 : m ≤ q.natDegree := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine IsPolyCoeffNatDegLePred6.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_step_hyp_60686.1
  have h_step_hyp_28920 : ∀ k, ConvexMeasureNs18.mvpolyPolyProdDef E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ConvexMeasureNs18.deriv_eq_of_mvpoly_poly_lem_198, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := ConvexMeasureNs18.deriv_tot_deg_le_of_mvpoly_poly_lem_10 none h_step_hyp_60686 (m - 1)
    have hG' := ConvexMeasureNs18.polynomial_rings_le_lem_1000 hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((ConvexMeasureNs18.polynomial_rings_le_lem_1526 (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← ConvexMeasureNs18.polynomial_rings_eq_of_mvpoly_poly_lem_446, h_step_hyp_28920]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← ConvexMeasureNs18.polynomial_rings_eq_of_mvpoly_poly_lem_446, h_step_hyp_28920, Nat.succ_eq_add_one, hsucc]
    exact coeff_ne_zero_of_val_lem

end PolynomialRingsNs10
end Arithmetic2.V.EffectiveForm
