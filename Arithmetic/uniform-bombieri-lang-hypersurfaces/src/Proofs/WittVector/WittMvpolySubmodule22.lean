module
public import Proofs.WittVector.WittMvpolySubmodule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def submoduleDef_112 {ι κ : Type} (w : ℝ) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) : Submodule K (AuxNs536 K n ι) :=
  (submoduleDef_85 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittDef_19 : WittVector p (AuxNs536 K n (α ⊕ β)) := wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den

def auxDef_224 : aux_sym_3628 p (α ⊕ β) (AuxNs536 K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittPrimeFinsetDef_7 n (wittDef_19 p K n den)

def aux_decl_93 [Finite α] [Finite β] (t : ℕ) : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β) :=
  ∑ I ∈ auxDef_12375 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittDef_19 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - aux_sym_8158 p I)) *
      ev K _ (auxDef_224 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end aux_sym_5167.aux_sym_10678.AuxNs2322
