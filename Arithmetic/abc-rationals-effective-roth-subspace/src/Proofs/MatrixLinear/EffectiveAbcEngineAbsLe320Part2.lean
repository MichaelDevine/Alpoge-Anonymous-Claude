import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.PolynomialRings.CoreArithmeticNs200IndexPolynomialRingsLe

namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (submoduleDef_258 submoduleDef_36 wittDef_82 wittSubspaceDef_564 IsSubmoduleAbsLtPred2)

theorem abs_le_lem_320 : IsPrimeMemPred14 := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : ConstantTuple.submoduleAbsDef_12 p dep ((1 - e) * N) y K ≤
      (submoduleAbsPrimeDef p dep N ((1 - e) * N)
        (((K.map (absDef_202 e)).map (G.absDef_576 y')).map (convex_measure_le_lem_586 e))).comap
        (submoduleDef_258 p dep (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := ExplicitBounds.CoreArithmeticNs200.mvpoly_poly_eq_lem_744 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) (y' z)) (wittSubspaceDef_564 T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end Arithmetic2.EffectiveAbcEngine
