module
public import Proofs.NumberField.NumberFieldFinsetSum2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_lem_3381 {j : ℕ} (hj : j < G.N) : ∃ g : auxDef_4947,
    (∀ k < G.n, aux_decl_574 g (G.X k) = fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ∧ aux_decl_574 g G.Z = G.aux_sym_1100 j := by
  classical
  let aux_sym_1042 : aux_sym_1797 → ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) := fun ω k => G.X k ω
  let W : aux_sym_1797 → aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀ := fun ω => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω)
  obtain ⟨h_step_10031, h_step_2275, hI⟩ := aux_sym_3104.mp G.aux_sym_4795
  obtain ⟨aux_sym_5944, h_step_11108, -⟩ := aux_sym_3104.mp h_step_2275
  obtain ⟨-, hCs, -⟩ := aux_sym_3104.mp h_step_11108
  have hW : AuxNs2909 W :=
    ((aux_iff_lem_1763 (E := fun i : Fin G.N => fun ω => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep aux_sym_1042 G.Z :=
    hI.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => congrArg Prod.fst h
  have h_step_16836 : Indep aux_sym_1042 W :=
    hI.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : AuxNs2909 fun ω => (aux_sym_1042 ω, G.Z ω) := aux_sym_3104.mpr ⟨h_step_10031, aux_sym_5944, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.aux_sym_4519 h_step_10031 h_step_16836 fun w : aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => zmodDef_268 b (G.aux_sym_10933 k) (G.finsetDef_11 k * aux_sym_1850 b w.1))
  have hZc : AuxNs2909 (G.aux_sym_1100 j) := aux_sym_1069.aux_sym_10511 hW
  have h_step_18485 := hSI.mono (aux_sym_1069.aux_lem_22342 _)
    (show auxDef_10189 (G.aux_sym_1100 j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := aux_sym_3104.mpr ⟨hS, hZc, h_step_18485⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (aux_sym_1069.aux_lem_22646 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end aux_sym_9833.Field.AuxNs1072
