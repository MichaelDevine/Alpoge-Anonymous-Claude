import Proofs.Measure.MeasureMvpolyTrace
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe7

namespace aux_sym_5167.AuxNs6095
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_8139 submoduleComapDef wittDef_21 aux_sym_5845 submoduleDef_41)

theorem aux_sym_1639 : primeDef_101 := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : aux_sym_10514.aux_sym_5434 p dep ((1 - e) * N) y K ≤
      (submodulePrimeDef_2 p dep N ((1 - e) * N)
        (((K.map (aux_sym_3626 e)).map (G.auxDef_14061 y')).map (aux_sym_1710 e))).comap
        (aux_sym_8139 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := aux_sym_4781.aux_sym_319.aux_lem_9297 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) (y' z)) (aux_sym_5845 T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ submoduleDef_41 p dep (aux_sym_7328 p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end aux_sym_5167.AuxNs6095
