module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerCoeff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def submodulePrimeDef_6 {ι κ : Type} (w : ℝ) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) : Submodule K (MatrixLinearNs166 K n ι) :=
  (submoduleAbsDef_16 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittDef_72 : WittVector p (MatrixLinearNs166 K n (α ⊕ β)) := wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den

def sumDef_26 : ArtinGaloisNs1088 p (α ⊕ β) (MatrixLinearNs166 K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittTeichmullerCoeffDef_6 n (wittDef_72 p K n den)

def norm_le_of_sum_lem [Finite α] [Finite β] (t : ℕ) : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β) :=
  ∑ I ∈ IsPrimePrimeLtPred6 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittDef_72 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - primeDef_202 p I)) *
      ev K _ (sumDef_26 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
