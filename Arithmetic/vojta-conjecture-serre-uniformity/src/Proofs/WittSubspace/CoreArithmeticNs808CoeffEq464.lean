import Proofs.CoreArithmetic.CoreArithmeticNs808PrimeEventuallyPred4

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs144

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem coeff_eq_lem_464 [DecidableEq ι] (a l : G.MatrixLinearNs1586 dep) :
    ((Pi.single a (1 : WittSubspaceNs46 p) : G.MatrixLinearNs1586 dep → WittSubspaceNs46 p) l).coeff 0 = (Pi.single a (1 : MatrixLinearNs370.AlgClosureLoc6 p) : G.MatrixLinearNs1586 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def wittSubspaceDef_454 (c : ι → MatrixLinearNs370.AlgClosureLoc6 p) : (G.MatrixLinearNs1586 dep → MatrixLinearNs370.AlgClosureLoc6 p) →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] (G.MatrixLinearNs1586 dep → MatrixLinearNs370.AlgClosureLoc6 p) where
  toFun x α := x α + if α.2 then c α.1.core_arithmetic_mem_lem_6 * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem witt_subspace_eq_zero_lem_92 (c : ι → MatrixLinearNs370.AlgClosureLoc6 p) : LinearMap.ker (wittSubspaceDef_454 (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [wittSubspaceDef_454] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [wittSubspaceDef_454, hf] using congrFun h (β, true)

end WittSubspaceNs144

open WittSubspaceNs144 in
theorem matrix_coeff_eq_lem : WittSubspaceNs144 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.matrix_linear_exists_lem dep y fun α : G.MatrixLinearNs1586 dep => Pi.single α (1 : WittSubspaceNs46 p)) α l).coeff 0) =
      wittSubspaceDef_454 (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) (G.MatrixLinearNs1586 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.matrix_linear_exists_lem, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, coeff_eq_lem_464] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [wittSubspaceDef_454, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) (G.MatrixLinearNs1586 dep)).linearIndependent.map'
    (wittSubspaceDef_454 (dep := dep) fun i => (y i).coeff 0) (witt_subspace_eq_zero_lem_92 _)
  rw [← key] at h
  exact h

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
