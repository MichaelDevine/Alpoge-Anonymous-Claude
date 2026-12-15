import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly16
import Proofs.PolynomialRings.ConstantTupleMvpolyPolyNe

open MvPolynomial
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 ConstantTuple

theorem polynomial_rings_prop_of_prime_lem_2 (h₁ : WittSubspaceNs722.IsWittMvpolyPolyLePred14) (h₂ : WittSubspaceNs722.IsWittMvpolyPolyLePred54) (h₃ : WittSubspaceNs722.IsWittMvpolyPolyLePred16) {B : ℕ → ℕ → ℕ → ℕ}
    (measurableDef_6 : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ submoduleDef_36 _ _ (wittDef_82 p _ ω) 1 θ) → Q = 0) :
    IsMvpolyPolyPrimeLePred12 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z
  refine witt_subspace_eq_zero_lem_66.2 fun I _ => ?_
  have IsPolyCoeffNatDegLePred6 : D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈ IsSubmoduleAbsLePred p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 N := supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha).trans (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p)
        (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ω) (Ξ l)) 1 θ :=
    fun ω h => supp_iff_lem_16.2 fun a ha => by
      have h1 := supp_iff_lem_16.1 (witt_subspace_mem_lem_36 I (hω ω h)) a ha
      have h2 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a := sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
      linarith
  have h0 := measurableDef_6 d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_step_hyp_60028 IsPolyCoeffNatDegLePred6)
    fun ω h => h₃ p _ ι dep d n Ξ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
