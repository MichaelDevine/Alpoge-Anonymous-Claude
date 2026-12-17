module
public import Proofs.Topology.ZmodPrimeTendsto2
public import Proofs.WittVector.WittMvpolySubmodule124

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096

def aux_sym_1754 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : aux_sym_3628 (ZMod (p ^ n))) : aux_sym_9450.aux_sym_3628 p (Fin 7) K :=
  aux_sym_9450.wittDef_21 p K fun l => ((z l).val : ℤ)

def auxDef_2058 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    AuxNs4792 (aux_sym_3628 (ZMod (p ^ n))) → Submodule K (aux_sym_9450.aux_sym_5392 p (aux_sym_9450.auxDef_13604 n) K N)
  | .t z T θ => aux_sym_9450.aux_decl_558 p (aux_sym_9450.auxDef_13604 n) K N (aux_sym_9450.submoduleComapDef (aux_sym_9450.auxDef_13604 n) K (aux_sym_1754 p K z) (aux_sym_9450.aux_sym_5845 T) (θ * N))
  | .c ω γ => aux_sym_9450.aux_decl_558 p (aux_sym_9450.auxDef_13604 n) K N (aux_sym_9450.submoduleDef_41 p (aux_sym_9450.auxDef_13604 n) K (fun l => (ω l : ℝ)) (γ * N))

def finrankSubmoduleDef_10 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def finrankEvalDef_2 : zmodPrimeDef_10 := fun p _ n N x y =>
  finrankSubmoduleDef_10 (x.eval (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) n N)) (y.eval (auxDef_2058 p (aux_sym_1256.aux_sym_7932 p) n N)) /
    Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_9450.aux_sym_5392 p (aux_sym_9450.auxDef_13604 n) (aux_sym_1256.aux_sym_7932 p) N)

end aux_sym_4249.AuxNs4096
