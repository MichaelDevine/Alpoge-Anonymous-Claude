import Proofs.CoreArithmetic.CMFieldPropertiesMatrix616

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs3604

def coreArithmeticDef_6 {α : Type} : ArtinGaloisJoinNs α → List α
  | .atom a => [a]
  | .sup x y => coreArithmeticDef_6 x ++ coreArithmeticDef_6 y
  | .inf x y => coreArithmeticDef_6 x ++ coreArithmeticDef_6 y

theorem abs_mem_lem_44 {α : Type} (x : ArtinGaloisJoinNs α) : x.CoreArithmeticNs186 (· ∈ coreArithmeticDef_6 x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end CoreArithmeticNs3604

open CoreArithmeticNs3604 in
theorem core_arithmetic_eq_lem_20310 (h₁ : WittSubspaceNs898) (h₂ : CoreArithmeticNs1104) : CoreArithmeticNs3604 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc IsConvexMeasureExistsPred82 hw
  obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := hc.transport (τ := fun _ : Fin (coreArithmeticDef_6 x).length => G.MatrixLinearNs1586 dep) Z (Matrix.of w)
    (fun i => matrixDef_616 dep ((coreArithmeticDef_6 x).get i).y)
    (fun i => G.wt dep ((coreArithmeticDef_6 x).get i).s ((coreArithmeticDef_6 x).get i).t) IsConvexMeasureExistsPred82 hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (matrixDef_616 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.matrix_linear_exists_lem dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := sum_ne_zero_of_abs_lem ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (abs_mem_lem_44 x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((coreArithmeticDef_6 x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end Arithmetic2.AllDegreesForm.CMFieldProperties
