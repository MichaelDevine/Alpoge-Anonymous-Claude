module

public import Proofs.FlatCostsAndLiouville

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} [Fintype V]

def aux_sym_3581 (θ : ℝ) (p : AuxNs119) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def aux_decl_429 (K : Set AuxNs119) (θ : ℝ) : ℝ := sSup (aux_sym_3581 θ '' K)

def aux_sym_8658 (K : Set AuxNs119) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, aux_decl_429 K θ) / 2

def integralDef_5 (y : V → AuxNs119) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, aux_decl_429 (Set.range y) θ) / 2

def integralDef_3 (y : V → AuxNs119) : ℝ := (∫ θ in Real.pi..2 * Real.pi, aux_decl_429 (Set.range y) θ) / 2

end aux_sym_4249.AuxNs65
