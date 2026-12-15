module
public import Proofs.WittSubspace.Subspace2ExpLe278
public import Proofs.WittSubspace.Subspace2TypesIdealDvdFin
public import Proofs.CombinatoricsGraph.Subspace2FieldProdLe18

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

def IsComputableEqPred108 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end Arithmetic2.Roth.Subspace2
