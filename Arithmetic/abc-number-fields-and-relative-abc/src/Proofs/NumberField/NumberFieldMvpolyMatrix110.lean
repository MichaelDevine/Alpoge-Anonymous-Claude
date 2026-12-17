import Proofs.NumberField.NumberFieldMvpolyCoeff2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace103

section

noncomputable section
namespace aux_sym_5167.V.AuxNs417
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [h_step_16048 : Fintype σ]
  [h_step_25465 : DecidableEq σ]
  [h_step_16792 : Fintype ν]
  [h_step_45736 : DecidableEq ν]
  [h_step_27452 : Fintype B]
  [h_step_43027 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.h_step_16048 System.h_step_25465 System.h_step_16792 System.h_step_45736 System.h_step_27452
    System.h_step_43027

namespace System
variable (S : System)

abbrev aux_sym_311 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure AuxNs400 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  aux_sym_9662 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  aux_sym_8284 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.aux_sym_311 lead
  dual : ∀ j s, P.aux_sym_1508 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def AuxNs400.gen {S : System} {lead : S.B → S.σ} (M : S.AuxNs400 lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end aux_sym_5167.V.AuxNs417
