import Proofs.PolynomialRings.RothPolynomialRings1134Part2
import Proofs.WittSubspace.PolynomialRingsNs2266LogAbsLe

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

theorem polynomial_rings_prop_of_mvpoly_poly_lem_736 {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ PolynomialRingsNs2010 F) (hQ : (Q : ℝ) * Real.log (PolynomialRingsNs2010 F) ≤ J) (j : Unit) :
    ArtinGaloisNs60 k Q J (mvpolyPolyMvpolyDef_88 F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := PolynomialRingsNs2266.Liouville.log_abs_le_lem_86 hL
      (PolynomialRingsNs2266.Liouville.coeff_abs_le_of_mvpoly_poly_lem F hL a j)
    have h2 : (Q : ℝ) * artinGaloisDef ((mvpolyPolyMvpolyDef_88 F j).coeff a) ≤ Q * Real.log (PolynomialRingsNs2010 F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_230 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (matrixMatrixDef_34 F x y) (mvpolyPolyMvpolyDef_88 F j)
    = 0 := by
  simp only [mvpolyPolyMvpolyDef_88, map_sub, eval_X, eval_rename]
  have deriv_card_coeff_prop_lem : (matrixMatrixDef_34 F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [deriv_card_coeff_prop_lem]
  exact sub_self _

theorem polynomial_rings_prop_lem_806 {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (matrix_eq_zero_lem_168 : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    ArtinGaloisNs60 k Q J (IsMvpolyPolyPropPred188 j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → ArtinGaloisNs60 k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [PolynomialRingsNs2266.Liouville.log_eq_zero_of_abs_lem (hc a), mul_zero]
      exact matrix_eq_zero_lem_168⟩
  have hX : ∀ i : Fin 3, ArtinGaloisNs60 k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : ArtinGaloisNs60 k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem polynomial_rings_eq_of_mvpoly_poly_lem_484 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (matrixMatrixDef_34 F x y) (IsMvpolyPolyPropPred188 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [IsMvpolyPolyPropPred188, matrixMatrixDef_34]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_476 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (matrixMatrixDef_34 F x y) (IsMvpolyPolyPropPred188 (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [IsMvpolyPolyPropPred188, matrixMatrixDef_34]

end ExplicitBounds.RothTheorem
