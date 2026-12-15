import Proofs.WittSubspace.WittSubspaceNs424ConvexMeasurePermPart3
import Proofs.WittSubspace.VAbelianHeights608Part2

section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [val_fld_2024 : Fintype σ]
  [val_fld_3148 : DecidableEq σ]
  [val_fld_2118 : Fintype ν]
  [val_fld_5534 : DecidableEq ν]
  [val_fld_3364 : Fintype B]
  [val_fld_5244 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.val_fld_2024 System.val_fld_3148 System.val_fld_2118 System.val_fld_5534 System.val_fld_3364
    System.val_fld_5244

namespace System
variable (S : System)

abbrev WittSubspaceNs64 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

structure ArtinGaloisNs80 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  polynomial_rings_prop_of_matrix_det_lem_8 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  polynomial_rings_eq_lem_5546 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.WittSubspaceNs64 lead
  dual : ∀ j s, P.deriv_sum_eq_of_coeff_lem j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ArtinGaloisNs80.gen {S : System} {lead : S.B → S.σ} (M : S.ArtinGaloisNs80 lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

end System

open System

end Arithmetic2.V.PolynomialRingsNs106
