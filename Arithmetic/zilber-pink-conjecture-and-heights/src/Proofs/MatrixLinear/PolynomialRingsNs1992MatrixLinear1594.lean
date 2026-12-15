import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValues
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74Part2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))}

private theorem matrix_linear_prop_lem_1594 {θ : ℝ} {A B : CoreArithmeticNs16 K (primeDef_54 r n)} (hA : IsIdealPrimePropPred p q θ A) (hB : IsIdealPrimePropPred p q θ B) :
    IsIdealPrimePropPred p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem matrix_linear_prop_lem_1876 {s t : ℝ} {A B : CoreArithmeticNs16 K (primeDef_54 r n)} (hA : IsIdealPrimePropPred p q s A) (hB : IsIdealPrimePropPred p q t B) :
    IsIdealPrimePropPred p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [sum_mem_lem_210]
  refine Ideal.sum_mem _ fun x hx => ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 x.1 + deg_ne_lem p 1 x.2 = deg_ne_lem p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, witt_subspace_le_lem_1044]
  by_cases h₁ : deg_ne_lem p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem matrix_linear_mem_lem_1554 : IsIdealPrimeLePred := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ IsIdealSuppAbsExistsPred p c Q, IsIdealPrimePropPred p q δ A := fun A hA I hI =>
    hq (PolynomialRingsNs1992.ideal_le_lem_74 (by linarith) Q (PolynomialRingsNs1992.witt_subspace_mem_lem_572 hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : IsIdealPrimePropPred p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => matrix_linear_prop_lem_1876 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => matrix_linear_prop_lem_1594 hx hy
    convert h using 2
    push_cast
    ring

end Arithmetic2.PolynomialRingsNs1992
