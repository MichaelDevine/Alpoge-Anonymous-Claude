module
public import Proofs.Derivation.DerivationMvpolyLog
public import Proofs.Derivation.DerivationMvpolyMatrixLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303

theorem aux_lem_14248 : auxDef_11755 := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(aux_sym_10227 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩

end aux_sym_5167.V.AuxNs1303
